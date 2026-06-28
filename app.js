/* =========================================================
   高爾頓板互動教材  app.js
   ========================================================= */
'use strict';

/* ---------- 通用工具 ---------- */
const $ = (s, r=document) => r.querySelector(s);
const $$ = (s, r=document) => [...r.querySelectorAll(s)];
function toast(msg){
  const t = $('#toast'); t.textContent = msg; t.classList.add('show');
  clearTimeout(toast._t); toast._t = setTimeout(()=>t.classList.remove('show'), 1800);
}

/* ---------- 分頁切換 ---------- */
function go(tab){
  $$('#tabs button').forEach(b=>b.classList.toggle('active', b.dataset.tab===tab));
  $$('.page').forEach(p=>p.classList.toggle('active', p.id===tab));
  window.scrollTo({top:0, behavior:'smooth'});
  if(tab==='sim') SIM.fit();
  if(tab==='principle') drawPrinciple();
  if(tab==='data') redrawData();
}
$('#tabs').addEventListener('click', e=>{
  const b = e.target.closest('button'); if(b) go(b.dataset.tab);
});

/* =========================================================
   數學：二項係數（巴斯卡三角形）
   ========================================================= */
function pascalRow(n){
  const r = [1];
  for(let k=0;k<n;k++) r.push(r[k]*(n-k)/(k+1));
  return r.map(Math.round);
}
// 把 n 排釘子的理想分布（n+1 個出口）映射到 slot 個收集槽
function idealDistribution(rows, slots){
  const row = pascalRow(rows);
  const total = row.reduce((a,b)=>a+b,0);
  const probs = row.map(v=>v/total);              // n+1 個出口的機率
  const out = new Array(slots).fill(0);
  // 把 n+1 個出口位置（0..1）累加到 slots 個槽
  probs.forEach((p,i)=>{
    const pos = (rows>0)? i/rows : 0.5;            // 0..1
    let s = Math.min(slots-1, Math.floor(pos*slots));
    out[s] += p;
  });
  return out;
}

/* =========================================================
   高爾頓板物理模擬器
   ========================================================= */
const SIM = (function(){
  const canvas = $('#simCanvas'), ctx = canvas.getContext('2d');
  const hist = $('#hist'), hctx = hist.getContext('2d');

  // 邏輯解析度（內部座標）
  const W = 640, H = 720;
  canvas.width = W; canvas.height = H;

  const cfg = {
    arrange:'tri', hSpace:1.5, vSpace:2.0, rows:12,
    tilt:90, lean:0, slots:9, balls:100
  };

  let pegs = [];          // {x,y,r}
  let slotLines = [];     // x 分隔線
  let slotCount = [];     // 各槽計數
  let balls = [];         // 活動中的球
  let settled = [];       // 已落定（堆疊顯示）的球
  let dropped = 0;
  let queue = 0;          // 還要釋放幾顆
  let dropTimer = 0;
  let running = true;
  let lastResult = null;  // 最近一次分布（給資料表）

  const BALL_R = 6;
  const PEG_R  = 4;
  const TOP_MARGIN = 70;      // 釘陣頂端
  const SIDE = 36;            // 左右牆內距
  const SLOT_TOP = H - 170;   // 收集槽頂端 y

  // 把 cm 轉成像素的縮放（讓畫面填滿）
  function buildPegs(){
    pegs = [];
    const usableW = W - SIDE*2;
    // 水平釘距像素：1cm→約 26px 範圍縮放
    const baseGap = cfg.hSpace * 22;           // 像素間距
    const rowGap  = cfg.vSpace * 19;           // 排距像素
    const fieldH  = SLOT_TOP - TOP_MARGIN - 30;
    const rows = cfg.rows;
    for(let r=0;r<rows;r++){
      const y = TOP_MARGIN + r*rowGap;
      if(y > SLOT_TOP-40) break;
      // 該排釘子數量隨間距決定，盡量填滿
      let n = Math.floor(usableW / baseGap);
      if(cfg.arrange==='straight'){
        // 直列：每排對齊，固定欄位
        for(let i=0;i<n;i++){
          const x = W/2 + (i-(n-1)/2)*baseGap;
          if(x>SIDE && x<W-SIDE) pegs.push({x,y,r:PEG_R});
        }
      } else {
        // 三角形交錯：奇數排偏移半格
        const offset = (r%2===0)?0:baseGap/2;
        for(let i=-1;i<=n;i++){
          let x = W/2 + (i-(n-1)/2)*baseGap + offset;
          // 不對稱：右密／左密 → 在一側壓縮間距
          if(cfg.arrange==='asymR' && x>W/2){
            x = W/2 + (x-W/2)*0.7;
          } else if(cfg.arrange==='asymL' && x<W/2){
            x = W/2 - (W/2-x)*0.7;
          }
          if(x>SIDE+4 && x<W-SIDE-4) pegs.push({x,y,r:PEG_R});
        }
      }
    }
    // 收集槽分隔線
    slotLines = [];
    const slotW = (W - SIDE*2)/cfg.slots;
    for(let i=0;i<=cfg.slots;i++) slotLines.push(SIDE + i*slotW);
    slotCount = new Array(cfg.slots).fill(0);
    settled = []; balls = []; dropped = 0; queue = 0;
    drawHist();
    updateStats();
  }

  function slotOf(x){
    const slotW = (W - SIDE*2)/cfg.slots;
    let s = Math.floor((x - SIDE)/slotW);
    return Math.max(0, Math.min(cfg.slots-1, s));
  }

  /* ---- 物理 ---- */
  // 前後角度：90°=完整重力；越小→重力分量小、摩擦阻尼大、隨機性增加
  function physParams(){
    const rad = cfg.tilt*Math.PI/180;
    const g = 0.18 * Math.sin(rad);            // 沿板重力（垂直分量）
    const friction = 1 - (0.012*(90-cfg.tilt)/30); // 斜→阻尼大
    const noise = 0.18 + (90-cfg.tilt)/30*0.22;     // 斜→更亂
    // 左右傾斜：正值＝右低 → 小球往右（+x）；放大係數讓幾度的傾斜也看得出偏移
    const gx = 0.18 * Math.sin(cfg.lean*Math.PI/180) * 1.7;
    return {g, gx, friction, noise};
  }

  function spawnBall(){
    // 釋放口固定在頂端中央，加入極小隨機
    balls.push({
      x: W/2 + (Math.random()-0.5)*3,
      y: 26,
      vx:(Math.random()-0.5)*0.4, vy:0,
      settled:false
    });
  }

  function step(){
    const P = physParams();
    const sub = 3;                // 子步驟，避免穿透
    for(let s=0;s<sub;s++){
      for(const b of balls){
        b.vy += P.g/sub;
        b.vx += P.gx/sub;
        b.vx *= P.friction;
        b.x  += b.vx/sub*1.0;
        b.y  += b.vy/sub*1.0;

        // 牆壁
        if(b.x < SIDE+BALL_R){ b.x=SIDE+BALL_R; b.vx=Math.abs(b.vx)*0.5; }
        if(b.x > W-SIDE-BALL_R){ b.x=W-SIDE-BALL_R; b.vx=-Math.abs(b.vx)*0.5; }

        // 釘子碰撞
        for(const p of pegs){
          const dx=b.x-p.x, dy=b.y-p.y;
          const rr=BALL_R+p.r;
          const d2=dx*dx+dy*dy;
          if(d2 < rr*rr){
            const d=Math.sqrt(d2)||0.0001;
            const nx=dx/d, ny=dy/d;
            // 推出
            const overlap=rr-d;
            b.x += nx*overlap; b.y += ny*overlap;
            // 反射速度
            const vn = b.vx*nx + b.vy*ny;
            b.vx -= 1.5*vn*nx; b.vy -= 1.5*vn*ny;
            // 加入左右隨機（碰撞後往左或往右）— 這是分布擴散的來源
            b.vx += (Math.random()-0.5)*P.noise + (b.vx>=0?0.02:-0.02);
            b.vx *= 0.86; b.vy *= 0.7;
          }
        }
      }
    }

    // 落入收集槽 → 堆疊定位
    for(let i=balls.length-1;i>=0;i--){
      const b=balls[i];
      if(b.y > SLOT_TOP - BALL_R){
        const s=slotOf(b.x);
        const stackH = settled.filter(q=>q.slot===s).length;
        const slotW=(W-SIDE*2)/cfg.slots;
        const cx = slotLines[s]+slotW/2;
        const cy = H-12-BALL_R - stackH*(BALL_R*1.85);
        settled.push({x:cx, y:Math.max(cy, SLOT_TOP+BALL_R), slot:s});
        slotCount[s]++;
        dropped++;
        balls.splice(i,1);
      }
    }
  }

  /* ---- 繪圖 ---- */
  function draw(){
    ctx.clearRect(0,0,W,H);
    // 背景板
    const grad=ctx.createLinearGradient(0,0,0,H);
    grad.addColorStop(0,'#0a1426'); grad.addColorStop(1,'#0a1020');
    ctx.fillStyle=grad; ctx.fillRect(0,0,W,H);
    // 板框
    ctx.strokeStyle='#2c3c5e'; ctx.lineWidth=2;
    ctx.strokeRect(SIDE-6,18,W-(SIDE-6)*2,H-30);

    // 漏斗/釋放口
    ctx.fillStyle='#5ee0c8';
    ctx.beginPath();
    ctx.moveTo(W/2-16,8); ctx.lineTo(W/2+16,8);
    ctx.lineTo(W/2+5,24); ctx.lineTo(W/2-5,24); ctx.closePath(); ctx.fill();

    // 釘子
    for(const p of pegs){
      ctx.beginPath(); ctx.arc(p.x,p.y,p.r,0,7);
      ctx.fillStyle='#7da2d8'; ctx.fill();
    }

    // 收集槽分隔
    ctx.strokeStyle='#33476e'; ctx.lineWidth=2;
    for(const x of slotLines){
      ctx.beginPath(); ctx.moveTo(x,SLOT_TOP); ctx.lineTo(x,H-8); ctx.stroke();
    }
    ctx.strokeStyle='#3ea6ff';
    ctx.beginPath(); ctx.moveTo(SIDE,SLOT_TOP); ctx.lineTo(W-SIDE,SLOT_TOP); ctx.stroke();

    // 已落定球
    for(const b of settled){
      ctx.beginPath(); ctx.arc(b.x,b.y,BALL_R,0,7);
      ctx.fillStyle='#ffd166'; ctx.fill();
    }
    // 活動球
    for(const b of balls){
      ctx.beginPath(); ctx.arc(b.x,b.y,BALL_R,0,7);
      ctx.fillStyle='#ff6b9d'; ctx.fill();
      ctx.strokeStyle='rgba(255,255,255,.4)'; ctx.lineWidth=1; ctx.stroke();
    }

    // 各槽數字
    ctx.fillStyle='#9fb2d4'; ctx.font='11px sans-serif'; ctx.textAlign='center';
    const slotW=(W-SIDE*2)/cfg.slots;
    for(let i=0;i<cfg.slots;i++){
      ctx.fillText(slotCount[i], slotLines[i]+slotW/2, H-2);
    }
  }

  function loop(){
    if(running){
      // 釋放排程
      if(queue>0){
        dropTimer++;
        if(dropTimer>=3){ spawnBall(); queue--; dropTimer=0; }
      }
      step();
    }
    draw();
    if(running && balls.length>0 || queue>0){ /* keep stats fresh */ }
    requestAnimationFrame(loop);
  }

  /* ---- 統計 ---- */
  function updateStats(){
    const total = slotCount.reduce((a,b)=>a+b,0);
    $('#liveCount').textContent = `場上：${balls.length} ｜ 已落下：${dropped}`;
    if(total===0){
      $('#sCenter').innerHTML='— <small>%</small>';
      $('#sLean').innerHTML='— <small></small>';
      drawHist(); return;
    }
    // 中間 3 槽（或中央 1/3）
    const c = cfg.slots;
    const midStart = Math.floor(c/2)-1, midEnd=Math.floor(c/2)+1;
    let mid=0; for(let i=midStart;i<=midEnd;i++) mid+=slotCount[i]||0;
    const centerPct = mid/total*100;
    // 左右
    let left=0,right=0; const half=(c-1)/2;
    for(let i=0;i<c;i++){ if(i<half) left+=slotCount[i]; else if(i>half) right+=slotCount[i]; }
    const leanPct=(right-left)/total*100;
    $('#sCenter').innerHTML = `${centerPct.toFixed(1)} <small>%</small>`;
    const dir = leanPct>3?'偏右':leanPct<-3?'偏左':'平衡';
    $('#sLean').innerHTML = `${leanPct>0?'+':''}${leanPct.toFixed(1)}<small> %（${dir}）</small>`;
    lastResult = {slots:[...slotCount], total, centerPct, leanPct};
    drawHist();
  }

  function drawHist(){
    const w=hist.width=300, h=hist.height=200;
    hctx.clearRect(0,0,w,h);
    hctx.fillStyle='#0a1120'; hctx.fillRect(0,0,w,h);
    const c=cfg.slots, total=slotCount.reduce((a,b)=>a+b,0);
    const maxC=Math.max(1,...slotCount);
    const padB=22, padT=10;
    const bw=(w-20)/c;
    // 實際長條
    for(let i=0;i<c;i++){
      const bh=(slotCount[i]/maxC)*(h-padB-padT);
      const x=10+i*bw, y=h-padB-bh;
      hctx.fillStyle = (i>=Math.floor(c/2)-1 && i<=Math.floor(c/2)+1)?'#3ea6ff':'#2a6fb0';
      hctx.fillRect(x+2,y,bw-4,bh);
    }
    // 理想鐘形（虛線）
    if(total>0){
      const ideal=idealDistribution(cfg.rows, c).map(p=>p*total);
      const maxI=Math.max(maxC, ...ideal);
      hctx.strokeStyle='#ffd166'; hctx.lineWidth=2; hctx.setLineDash([4,3]);
      hctx.beginPath();
      for(let i=0;i<c;i++){
        const bh=(ideal[i]/maxC)*(h-padB-padT);
        const x=10+i*bw+bw/2, y=h-padB-bh;
        i===0?hctx.moveTo(x,y):hctx.lineTo(x,y);
      }
      hctx.stroke(); hctx.setLineDash([]);
    }
    hctx.fillStyle='#5a6f95'; hctx.font='9px sans-serif'; hctx.textAlign='center';
    for(let i=0;i<c;i++) hctx.fillText(i+1, 10+i*bw+bw/2, h-8);
  }

  /* ---- 控制介面 ---- */
  function bindControls(){
    $('#cArrange').addEventListener('change',e=>{cfg.arrange=e.target.value; buildPegs();});
    const sl=(id,key,fmt)=>{
      const el=$(id), out=$('#v'+key.charAt(0).toUpperCase()+key.slice(1));
    };
    $('#cHspace').addEventListener('input',e=>{cfg.hSpace=+e.target.value; $('#vHspace').textContent=cfg.hSpace.toFixed(1)+' cm'; buildPegs();});
    $('#cVspace').addEventListener('input',e=>{cfg.vSpace=+e.target.value; $('#vVspace').textContent=cfg.vSpace.toFixed(1)+' cm'; buildPegs();});
    $('#cRows').addEventListener('input',e=>{cfg.rows=+e.target.value; $('#vRows').textContent=cfg.rows+' 排'; buildPegs();});
    $('#cTilt').addEventListener('input',e=>{cfg.tilt=+e.target.value; $('#vTilt').textContent=cfg.tilt+'°'+(cfg.tilt===90?'（直立）':'（傾斜）');});
    $('#cLean').addEventListener('input',e=>{
      cfg.lean=+e.target.value;
      const v=cfg.lean;
      $('#vLean').textContent = v===0?'水平':(v<0?`左低 ${-v}°`:`右低 ${v}°`);
    });
    $('#cSlots').addEventListener('click',e=>{
      const b=e.target.closest('button'); if(!b)return;
      $$('#cSlots button').forEach(x=>x.classList.remove('on'));
      b.classList.add('on'); cfg.slots=+b.dataset.v; buildPegs();
    });
    $('#cBalls').addEventListener('input',e=>{cfg.balls=+e.target.value; $('#vBalls').textContent=cfg.balls+' 顆';});

    $('#dropBtn').addEventListener('click',()=>{ queue+=cfg.balls; running=true; $('#pauseBtn').textContent='⏸ 暫停'; });
    $('#pauseBtn').addEventListener('click',()=>{
      running=!running; $('#pauseBtn').textContent=running?'⏸ 暫停':'▶ 繼續';
    });
    $('#clearBtn').addEventListener('click',()=>{ buildPegs(); });

    // 統計每 200ms 更新一次（球落定時）
    setInterval(updateStats, 250);
  }

  function applyPreset(p){
    Object.assign(cfg, p);
    $('#cArrange').value=cfg.arrange;
    $('#cHspace').value=cfg.hSpace; $('#vHspace').textContent=cfg.hSpace.toFixed(1)+' cm';
    $('#cVspace').value=cfg.vSpace; $('#vVspace').textContent=cfg.vSpace.toFixed(1)+' cm';
    $('#cRows').value=cfg.rows; $('#vRows').textContent=cfg.rows+' 排';
    $('#cTilt').value=cfg.tilt; $('#vTilt').textContent=cfg.tilt+'°'+(cfg.tilt===90?'（直立）':'（傾斜）');
    $('#cLean').value=cfg.lean; $('#vLean').textContent=cfg.lean===0?'水平':(cfg.lean<0?`左低 ${-cfg.lean}°`:`右低 ${cfg.lean}°`);
    $$('#cSlots button').forEach(x=>x.classList.toggle('on', +x.dataset.v===cfg.slots));
    $('#cBalls').value=cfg.balls; $('#vBalls').textContent=cfg.balls+' 顆';
    buildPegs();
  }

  function fit(){
    // canvas 以 CSS 自適應寬度，內部解析度固定
  }

  // 初始化
  bindControls();
  buildPegs();
  loop();

  return {
    applyPreset, fit,
    getCfg:()=>({...cfg}),
    getResult:()=>lastResult,
    reset(){ applyPreset({arrange:'tri',hSpace:1.5,vSpace:2.0,rows:12,tilt:90,lean:0,slots:9,balls:100}); }
  };
})();

function resetControls(){ SIM.reset(); toast('已還原預設值'); }

/* =========================================================
   首頁 Hero 小動畫（裝飾用迷你高爾頓板）
   ========================================================= */
(function heroAnim(){
  const cv=$('#heroCanvas'); if(!cv)return;
  const ctx=cv.getContext('2d');
  const PAD=14, BINS=11, ROWS=BINS-1;   // ROWS 次左右選擇 → 二項分布(n=10) → 鐘形
  let pegs=[], balls=[], bins=[], W,H, ready=false;
  let pegTop, pegBot, rowGap, binTop, binW, gap, step;

  function build(){
    cv.width=cv.clientWidth; cv.height=cv.clientHeight;
    W=cv.width; H=cv.height; if(W<10){ready=false;return;}
    binTop=H-58; pegTop=30; pegBot=binTop-14;
    rowGap=(pegBot-pegTop)/ROWS;
    binW=(W-PAD*2)/BINS; gap=binW; step=gap/2;   // 落點恰好對齊各槽中心
    // 釘陣（交錯排列，純裝飾）
    pegs=[];
    for(let r=0;r<ROWS;r++){
      const y=pegTop+r*rowGap, off=(r%2)?gap/2:0;
      for(let i=-1;i<=BINS;i++){
        const x=W/2+(i-(BINS-1)/2)*gap+off;
        if(x>PAD+3&&x<W-PAD-3)pegs.push({x,y});
      }
    }
    bins=new Array(BINS).fill(0);
    balls=[];
    ready=true;
  }
  // 球從中央落下，每經過一排釘子隨機往左或往右半格 → 自然形成鐘形
  function spawn(){ balls.push({x:W/2, tx:W/2, y:8, vy:0, row:0}); }

  let t=0;
  function frame(){
    if(!ready){build(); requestAnimationFrame(frame); return;}
    t++; if(t%7===0 && balls.length<26) spawn();
    ctx.clearRect(0,0,W,H);

    // 釘子
    ctx.fillStyle='#6f93c9';
    for(const p of pegs){ctx.beginPath();ctx.arc(p.x,p.y,2.2,0,7);ctx.fill();}

    // 收集槽分隔線
    ctx.strokeStyle='#2a3a5c'; ctx.lineWidth=1;
    for(let i=0;i<=BINS;i++){ctx.beginPath();ctx.moveTo(PAD+i*binW,binTop);ctx.lineTo(PAD+i*binW,H-5);ctx.stroke();}

    // 長條（鐘形分布）
    const mx=Math.max(1,...bins), maxH=(H-5)-binTop-2;
    for(let i=0;i<BINS;i++){
      const bh=(bins[i]/mx)*maxH;
      const x=PAD+i*binW;
      const g=ctx.createLinearGradient(0,(H-5)-bh,0,H-5);
      g.addColorStop(0,'#5ee0c8'); g.addColorStop(1,'rgba(94,224,200,.35)');
      ctx.fillStyle=g; ctx.fillRect(x+1.5,(H-5)-bh,binW-3,bh);
    }

    // 球：重力下落＋每排隨機左右半格
    for(let i=balls.length-1;i>=0;i--){
      const b=balls[i];
      b.vy+=0.16; b.y+=b.vy;
      b.x += (b.tx-b.x)*0.3;                       // 平滑移向目標欄位（zig-zag）
      const ry=pegTop+b.row*rowGap;
      if(b.row<ROWS && b.y>=ry){
        b.tx += (Math.random()<0.5?-1:1)*step;     // 往左或往右半格
        b.tx = Math.max(PAD+step, Math.min(W-PAD-step, b.tx));
        b.row++;
      }
      ctx.fillStyle='#ffd166';
      ctx.beginPath(); ctx.arc(b.x,b.y,3.2,0,7); ctx.fill();
      if(b.y>=binTop){
        let s=Math.round((b.tx-W/2)/gap)+(BINS-1)/2;
        s=Math.max(0,Math.min(BINS-1,s));
        bins[s]++; balls.splice(i,1);
      }
    }
    if(bins.reduce((a,b)=>a+b,0)>260) bins=bins.map(v=>v*0.55);  // 緩慢衰減，持續動畫
    requestAnimationFrame(frame);
  }
  window.addEventListener('resize',()=>{ready=false;});
  frame();
})();

/* =========================================================
   科學原理：巴斯卡三角形 + 二項分布圖
   ========================================================= */
function drawPrinciple(){
  const rows=+$('#pRows').value;
  $('#vProws').textContent=rows+' 排';
  // 巴斯卡三角形
  const host=$('#pascal'); host.innerHTML='';
  for(let n=0;n<=rows;n++){
    const r=pascalRow(n);
    const div=document.createElement('div'); div.className='prow';
    const max=Math.max(...pascalRow(rows));
    r.forEach(v=>{
      const c=document.createElement('div'); c.className='pcell';
      if(n===rows && v===Math.max(...r)) c.classList.add('hot');
      c.textContent=v; div.appendChild(c);
    });
    host.appendChild(div);
  }
  // 二項分布長條圖
  const cv=$('#binChart'), ctx=cv.getContext('2d');
  const w=cv.width, h=cv.height;
  ctx.clearRect(0,0,w,h); ctx.fillStyle='#0a1120'; ctx.fillRect(0,0,w,h);
  const row=pascalRow(rows), max=Math.max(...row);
  const padB=26,padT=14, bw=(w-30)/row.length;
  row.forEach((v,i)=>{
    const bh=(v/max)*(h-padB-padT);
    const x=15+i*bw, y=h-padB-bh;
    const g=ctx.createLinearGradient(0,y,0,h-padB);
    g.addColorStop(0,'#5ee0c8'); g.addColorStop(1,'#2a7fd6');
    ctx.fillStyle=g; ctx.fillRect(x+2,y,bw-4,bh);
    ctx.fillStyle='#9fb2d4'; ctx.font='10px sans-serif'; ctx.textAlign='center';
    if(row.length<=9) ctx.fillText(v, x+bw/2, y-4);
  });
  // 鐘形曲線疊線
  ctx.strokeStyle='#ffd166'; ctx.lineWidth=2; ctx.beginPath();
  row.forEach((v,i)=>{const bh=(v/max)*(h-padB-padT);const x=15+i*bw+bw/2,y=h-padB-bh;i===0?ctx.moveTo(x,y):ctx.lineTo(x,y);});
  ctx.stroke();
}
$('#pRows').addEventListener('input', drawPrinciple);

/* =========================================================
   實驗設計：8 組實驗 + 一鍵套用
   ========================================================= */
const EXPERIMENTS = [
  { g:1, code:'實驗 1-1', title:'三角形排列 vs 直列排列',
    aim:'比較釘子採三角形交錯與直列排列時，落點分布是否不同。',
    hypo:'三角形交錯讓小球有較多左右碰撞，較易形成中間多兩側少；直列排列路徑較固定，分布較不明顯。',
    iv:'釘子排列方式', groups:'三角形交錯、直列排列', dv:'各槽小球數、中間集中比例',
    preset:{arrange:'tri',hSpace:1.5,vSpace:2.0,rows:12,tilt:90,lean:0,slots:9,balls:100},
    alt:{label:'切換為直列排列', preset:{arrange:'straight'}} },
  { g:1, code:'實驗 1-2', title:'對稱 vs 不對稱排列',
    aim:'探討左右結構不對稱時，小球落點是否偏向某一側。',
    hypo:'不對稱排列使碰撞機會不平均，可能造成落點偏向左或右。',
    iv:'釘子排列是否對稱', groups:'對稱排列、不對稱排列', dv:'左側比例、右側比例、左右差距',
    preset:{arrange:'asymR',hSpace:1.5,vSpace:2.0,rows:12,tilt:90,lean:0,slots:9,balls:100},
    alt:{label:'切回對稱排列', preset:{arrange:'tri'}} },
  { g:2, code:'實驗 2-1', title:'不同水平釘距',
    aim:'探討釘子左右間距不同時，分布變得較集中或較分散。',
    hypo:'釘距太小易卡球或碰撞過多；太大碰撞不足；適中較易形成穩定分布。',
    iv:'水平釘距', groups:'1 cm、1.5 cm、2 cm', dv:'各槽小球數、中間集中比例、卡球次數',
    preset:{arrange:'tri',hSpace:1.0,vSpace:2.0,rows:12,tilt:90,lean:0,slots:9,balls:100},
    alt:{label:'改成 2 cm 釘距', preset:{hSpace:2.0}} },
  { g:2, code:'實驗 2-2', title:'不同垂直排距',
    aim:'探討釘子上下排距不同時，碰撞次數與落點分布是否改變。',
    hypo:'排距小時連續碰撞較不穩定；排距大時速度增加、彈跳較明顯。',
    iv:'垂直排距', groups:'1.5 cm、2 cm、2.5 cm', dv:'各槽小球數、分布範圍、卡/彈出次數',
    preset:{arrange:'tri',hSpace:1.5,vSpace:1.5,rows:12,tilt:90,lean:0,slots:9,balls:100},
    alt:{label:'改成 2.5 cm 排距', preset:{vSpace:2.5}} },
  { g:3, code:'實驗 3-1', title:'板面前後傾斜角度',
    aim:'探討高爾頓板直立程度不同時，落點分布是否改變。',
    hypo:'越接近垂直摩擦影響小、落點穩定；較斜時與板面接觸多，摩擦與滾動改變分布。',
    iv:'板面前後角度', groups:'90°、80°、70°', dv:'各槽小球數、中間集中比例、卡球次數',
    preset:{arrange:'tri',hSpace:1.5,vSpace:2.0,rows:12,tilt:90,lean:0,slots:9,balls:100},
    alt:{label:'改成 70° 傾斜', preset:{tilt:70}} },
  { g:3, code:'實驗 3-2', title:'板面左右傾斜',
    aim:'探討高爾頓板左右不水平時，小球是否偏向較低一側。',
    hypo:'右側較低小球易落右；左側較低易落左。',
    iv:'板面左右傾斜方向', groups:'水平、左低 3°、右低 3°', dv:'左側比例、右側比例、左右差距',
    preset:{arrange:'tri',hSpace:1.5,vSpace:2.0,rows:12,tilt:90,lean:3,slots:9,balls:100},
    alt:{label:'改成左低 3°', preset:{lean:-3}} },
  { g:4, code:'實驗 4-1', title:'不同收集槽數量',
    aim:'探討收集槽數量不同時，是否影響對分布的判讀。',
    hypo:'槽太少分布粗略；槽較多可細緻觀察但記錄較複雜。',
    iv:'收集槽數量', groups:'7 格、9 格、11 格', dv:'各槽小球數、分布圖形、判讀清楚程度',
    preset:{arrange:'tri',hSpace:1.5,vSpace:2.0,rows:12,tilt:90,lean:0,slots:7,balls:100},
    alt:{label:'改成 11 格', preset:{slots:11}} },
  { g:4, code:'實驗 4-2', title:'不同收集槽寬度',
    aim:'探討收集槽寬度不同時，是否影響落點統計結果。',
    hypo:'槽太窄小球易彈出或卡邊；太寬落點差異被合併、分布不精細。',
    iv:'收集槽寬度', groups:'1.5 cm、2 cm、2.5 cm（以槽數模擬：槽多＝較窄）', dv:'各槽小球數、彈出次數、記錄清楚度',
    preset:{arrange:'tri',hSpace:1.5,vSpace:2.0,rows:12,tilt:90,lean:0,slots:11,balls:100},
    alt:{label:'改成較寬（7 格）', preset:{slots:7}} },
];

function renderExperiments(){
  const host=$('#expList'); host.innerHTML='';
  const goalNames={1:'目的一 · 釘子排列',2:'目的二 · 釘子間距',3:'目的三 · 傾斜角度',4:'目的四 · 收集槽'};
  let lastG=0;
  EXPERIMENTS.forEach((ex,idx)=>{
    if(ex.g!==lastG){
      lastG=ex.g;
      const hd=document.createElement('div');
      hd.innerHTML=`<div class="spacer"></div><span class="badge b${ex.g}">${goalNames[ex.g]}</span>`;
      host.appendChild(hd);
    }
    const div=document.createElement('div');
    div.className=`card exp g${ex.g}`; div.style.marginTop='12px';
    div.innerHTML=`
      <h3><span class="tag">${ex.code}</span> ${ex.title}</h3>
      <div class="vrow"><span>實驗目的</span><span>${ex.aim}</span></div>
      <div class="vrow"><span>實驗假設</span><span>${ex.hypo}</span></div>
      <div class="vrow"><span>操縱變因</span><span>${ex.iv}</span></div>
      <div class="vrow"><span>實驗組別</span><span>${ex.groups}</span></div>
      <div class="vrow"><span>應變變因</span><span>${ex.dv}</span></div>
      <div class="simbar">
        <button class="btn primary mini" data-i="${idx}">套用到模擬器 ▶</button>
        <button class="btn ghost mini" data-alt="${idx}">${ex.alt.label}</button>
      </div>`;
    host.appendChild(div);
  });
  host.addEventListener('click',e=>{
    const ap=e.target.closest('[data-i]'), al=e.target.closest('[data-alt]');
    if(ap){ const ex=EXPERIMENTS[+ap.dataset.i]; SIM.applyPreset(ex.preset); go('sim'); toast(`已套用「${ex.code} ${ex.title}」`);}
    if(al){ const ex=EXPERIMENTS[+al.dataset.alt]; SIM.applyPreset({...ex.preset,...ex.alt.preset}); go('sim'); toast(`已套用對照組設定`);}
  });
}
renderExperiments();

/* =========================================================
   資料記錄表
   ========================================================= */
const dataBody=$('#dataBody');
function makeRow(label='', vals=null){
  const tr=document.createElement('tr');
  let cells=`<td><input type="text" value="${label}" style="width:90px;text-align:left" placeholder="如：三角形-1"></td>`;
  for(let i=0;i<9;i++) cells+=`<td><input type="number" min="0" value="${vals?vals[i]:''}" class="dv"></td>`;
  cells+=`<td class="calc cT">0</td><td class="calc cC">—</td><td class="calc cL">—</td>`;
  tr.innerHTML=cells;
  tr.querySelectorAll('.dv').forEach(inp=>inp.addEventListener('input',redrawData));
  dataBody.appendChild(tr);
  return tr;
}
function addRow(){ makeRow(); }
function clearData(){ dataBody.innerHTML=''; makeRow('三角形-1'); makeRow('三角形-2'); makeRow('三角形-3'); redrawData(); }

function rowVals(tr){ return [...tr.querySelectorAll('.dv')].map(i=>+i.value||0); }

function redrawData(){
  let last=null;
  $$('#dataBody tr').forEach(tr=>{
    const v=rowVals(tr); const total=v.reduce((a,b)=>a+b,0);
    const mid=v[3]+v[4]+v[5];
    const left=v[0]+v[1]+v[2]+v[3], right=v[5]+v[6]+v[7]+v[8];
    tr.querySelector('.cT').textContent=total;
    tr.querySelector('.cC').textContent= total? (mid/total*100).toFixed(0)+'%':'—';
    const diff= total? ((right-left)/total*100):0;
    tr.querySelector('.cL').textContent= total? (diff>2?'偏右':diff<-2?'偏左':'平衡'):'—';
    if(total>0) last={v,total,mid,left,right,diff};
  });
  // 圖表＋指標
  const cv=$('#dataChart'), ctx=cv.getContext('2d'), w=cv.width,h=cv.height;
  ctx.clearRect(0,0,w,h); ctx.fillStyle='#0a1120'; ctx.fillRect(0,0,w,h);
  if(last){
    const max=Math.max(1,...last.v), bw=(w-30)/9, padB=24,padT=12;
    last.v.forEach((val,i)=>{
      const bh=(val/max)*(h-padB-padT), x=15+i*bw, y=h-padB-bh;
      ctx.fillStyle=(i>=3&&i<=5)?'#3ea6ff':'#2a6fb0'; ctx.fillRect(x+2,y,bw-4,bh);
      ctx.fillStyle='#9fb2d4';ctx.font='10px sans-serif';ctx.textAlign='center';
      if(val)ctx.fillText(val,x+bw/2,y-3);
      ctx.fillText(i+1,x+bw/2,h-8);
    });
    $('#dCenter').textContent=(last.mid/last.total*100).toFixed(1)+'%';
    $('#dLeft').textContent=(last.left/last.total*100).toFixed(1)+'%';
    $('#dRight').textContent=(last.right/last.total*100).toFixed(1)+'%';
    $('#dDiff').textContent=(Math.abs(last.diff)).toFixed(1)+'%（'+(last.diff>2?'偏右':last.diff<-2?'偏左':'平衡')+'）';
    $('#dRead').textContent= last.mid/last.total>0.45?'分布集中於中央 ✅':(Math.abs(last.diff)>15?'明顯左右偏移 ⚠️':'分布略為分散');
  } else {
    ['dCenter','dLeft','dRight','dDiff','dRead'].forEach(id=>$('#'+id).textContent='—');
  }
}
function fillFromSim(){
  const r=SIM.getResult();
  if(!r||r.total===0){ toast('模擬器尚無結果，請先釋放小球'); return; }
  // 將模擬槽數對映到 9 格
  let v9=new Array(9).fill(0);
  const c=r.slots.length;
  if(c===9){ v9=r.slots.slice(); }
  else { // 重新分桶到 9
    r.slots.forEach((cnt,i)=>{ const pos=i/(c-1); let s=Math.min(8,Math.floor(pos*9)); v9[s]+=cnt; });
  }
  makeRow('模擬-'+(dataBody.children.length+1), v9);
  redrawData();
  toast('已帶入模擬器最新結果');
}
clearData();

/* 初始繪製 */
drawPrinciple();
