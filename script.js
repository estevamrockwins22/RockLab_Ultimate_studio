'use strict';
/* ROCKLAB ULTIMATE STUDIO: um AudioContext para todos os módulos (44,1 kHz, exigido pelo modelo de separação) */
const RL={ctx:new AudioContext({sampleRate:44100,latencyHint:'interactive'})};
RL.go=v=>{
  RL.stopDAW?.();RL.stopSplit?.();RL.stopMaster?.();
  const id={home:'home',studio:'daw',pedals:'daw',split:'split',master:'master'}[v];
  document.querySelectorAll('.module').forEach(x=>x.hidden=x.id!=='m-'+id);
  document.getElementById('m-daw').dataset.v=v;
  document.querySelectorAll('#side button').forEach(b=>b.classList.toggle('on',b.dataset.go===v));
  if(v==='master')RL.showMaster();
};
document.addEventListener('click',e=>{const b=e.target.closest('[data-go]');if(b){RL.ctx.resume();RL.go(b.dataset.go)}});

/* ===== MASTERIZAÇÃO ===== */
(()=>{
'use strict';
const root=document.getElementById('m-master'),$=s=>root.querySelector(s), db=x=>20*Math.log10(x+1e-12), lin=d=>10**(d/20);
let ac, live=null, tracks=[], playing=false, t0=0, pos=0, bypass=false;

/* [chave, rótulo, mín, máx, passo, padrão] */
const CH=[['gain','Ganho dB',-24,24,.5,0],['pan','Pan',-1,1,.05,0],['vol','Volume dB',-60,6,.5,0]];
const FX={'Equalizador':[['hp','Low cut Hz',20,1000,5,20],['lp','High cut Hz',1000,20000,100,20000],['ls','Low shelf dB',-15,15,.5,0],['bf','Bell Hz',80,10000,10,1000],['bg','Bell dB',-15,15,.5,0],['bq','Bell Q',.2,10,.1,1],['hs','High shelf dB',-15,15,.5,0]],
'Compressor':[['thr','Threshold dB',-60,0,1,0],['ratio','Ratio',1,20,.5,1],['att','Attack s',0,.2,.001,.01],['rel','Release s',.02,1,.01,.2],['knee','Knee dB',0,30,1,6],['mk','Makeup dB',0,18,.5,0]],
'Efeitos':[['drive','Saturação',0,10,.1,0],['rev','Reverb',0,1,.01,0],['dly','Delay',0,1,.01,0],['dt','Tempo delay s',.05,1,.01,.3]]};
const MASTER=[['ls','Graves dB',-12,12,.5,0],['bg','Médios dB',-12,12,.5,0],['hs','Agudos dB',-12,12,.5,0],['thr','Comp. threshold dB',-40,0,1,0],['ratio','Comp. ratio',1,8,.1,1],['drive','Saturação',0,4,.1,0],['width','Largura estéreo',0,2,.05,1],['push','Loudness (entrada) dB',-12,18,.1,0],['ceil','Teto dBFS',-6,0,.1,-1]];
const defs=l=>Object.fromEntries(l.map(c=>[c[0],c[5]]));
const chDefs=()=>defs([...CH,...Object.values(FX).flat()]);
let master=defs(MASTER);
const NEUTRAL={...master,ceil:0};

/* EQ e compressor: pontos de partida para rock */
const PRESETS={'Guitarra base':{hp:90,bf:400,bg:-3,hs:2,thr:-18,ratio:3},'Guitarra solo':{hp:120,bf:2500,bg:3,dly:.18,thr:-20,ratio:3},
'Baixo (Rock Bass)':{hp:35,ls:3,bf:800,bg:2,thr:-22,ratio:4,att:.02},'Bateria (Drum Bus)':{ls:2,hs:2,thr:-16,ratio:3,att:.03,rel:.15},
'Caixa':{hp:100,bf:200,bg:3,hs:3,thr:-18,ratio:4,att:.012},'Bumbo':{hp:30,ls:4,bf:350,bg:-5,thr:-18,ratio:4,att:.025},
'Voz masculina':{hp:80,bf:3000,bg:3,hs:2,thr:-22,ratio:4,rev:.12},'Voz feminina':{hp:110,bf:4500,bg:2,hs:3,thr:-22,ratio:3.5,rev:.12}};
/* perfil: [LUFS alvo, graves, médios, agudos, threshold, ratio, saturação, largura] */
const PROFILES={'Classic Rock':[-12,1,0,1,-14,2,.6,1.05],'Alternative Rock':[-11,1,-1,2,-16,2.5,.8,1.15],'Hard Rock':[-10,2,0,1.5,-16,3,1,1.1],'Heavy Metal':[-9,2,-2,2,-18,3.5,1,1.15],'Grunge':[-11,1.5,1,-.5,-15,2.5,1.6,1],'Pop Rock':[-10,.5,0,2,-16,2.5,.4,1.2],'Punk Rock':[-9,0,1.5,1,-18,3.5,1.4,1],'Modern Rock':[-9,1.5,-1,2,-18,3,.8,1.2],'Vintage Analog':[-14,1.5,.5,-1.5,-12,1.8,2,.95],'Radio Ready':[-9,1,0,2,-19,4,.6,1.1]};

const curve=f=>Float32Array.from({length:4097},(_,i)=>f(i/2048-1));
const sat=k=>k>0?curve(x=>Math.tanh(k*x)/k):null;
function impulse(c){const b=c.createBuffer(2,c.sampleRate*1.8,c.sampleRate);for(let n=0;n<2;n++){const d=b.getChannelData(n);let s=1+n;for(let i=0;i<d.length;i++){s=(s*16807)%2147483647;d[i]=(s/1073741823-1)*(1-i/d.length)**3}}return b}
const chain=(...n)=>n.reduce((a,b)=>(a.connect(b),b));
const filt=(c,type,f,q=.707)=>{const n=c.createBiquadFilter();n.type=type;n.frequency.value=f;n.Q.value=q;return n};
const set=(p,v)=>p.value=v;

/* O mesmo grafo serve à reprodução e à exportação */
function buildMaster(c,getP){
  const input=c.createGain(),ls=filt(c,'lowshelf',120),mid=filt(c,'peaking',1500,.7),hs=filt(c,'highshelf',7000),comp=c.createDynamicsCompressor(),sh=c.createWaveShaper(),
  st=c.createGain(),split=c.createChannelSplitter(2),merge=c.createChannelMerger(2),g=[0,1,2,3].map(()=>c.createGain()),push=c.createGain(),lim=c.createDynamicsCompressor(),clip=c.createWaveShaper();
  st.channelCount=2;st.channelCountMode='explicit';sh.oversample='2x';
  chain(input,ls,mid,hs,comp,sh,st,split);
  [[0,0],[1,0],[0,1],[1,1]].forEach(([i,o],k)=>{split.connect(g[k],i);g[k].connect(merge,0,o)});
  chain(merge,push,lim,clip);
  const update=()=>{const p=getP();set(ls.gain,p.ls);set(mid.gain,p.bg);set(hs.gain,p.hs);set(comp.threshold,p.thr);set(comp.ratio,p.ratio);set(comp.attack,.015);set(comp.release,.2);sh.curve=sat(p.drive);
    const a=(1+p.width)/2,b=(1-p.width)/2;[a,b,b,a].forEach((v,k)=>set(g[k].gain,v));set(push.gain,lin(p.push));
    set(lim.threshold,p.ceil<0?p.ceil-1:0);set(lim.ratio,p.ceil<0?20:1);set(lim.knee,0);set(lim.attack,.001);set(lim.release,.1);
    const m=lin(p.ceil);clip.curve=curve(x=>Math.max(-m,Math.min(m,x)))};
  update();return{input,out:clip,update}
}
function buildTrack(c,t,dest,ir){
  const input=c.createGain(),hp=filt(c,'highpass',20),lp=filt(c,'lowpass',20000),ls=filt(c,'lowshelf',150),bell=filt(c,'peaking',1000,1),hs=filt(c,'highshelf',6000),
  comp=c.createDynamicsCompressor(),mk=c.createGain(),sh=c.createWaveShaper(),pan=c.createStereoPanner(),vol=c.createGain(),rv=c.createConvolver(),rg=c.createGain(),d=c.createDelay(1),fb=c.createGain(),dg=c.createGain();
  chain(input,hp,lp,ls,bell,hs,comp,mk,sh,pan,vol,dest);rv.buffer=ir;chain(vol,rv,rg,dest);chain(vol,d,dg,dest);chain(d,fb,d);set(fb.gain,.35);sh.oversample='2x';
  const update=()=>{const p=t.p,solo=tracks.some(x=>x.solo);
    set(input.gain,lin(p.gain)*(t.inv?-1:1));set(hp.frequency,p.hp);set(lp.frequency,Math.min(p.lp,c.sampleRate/2));set(ls.gain,p.ls);set(bell.frequency,p.bf);set(bell.gain,p.bg);set(bell.Q,p.bq);set(hs.gain,p.hs);
    for(const[k,n]of[['threshold','thr'],['ratio','ratio'],['attack','att'],['release','rel'],['knee','knee']])set(comp[k],p[n]);
    set(mk.gain,lin(p.mk));sh.curve=sat(p.drive);set(pan.pan,p.pan);set(vol.gain,t.mute||(solo&&!t.solo)||p.vol<=-60?0:lin(p.vol));set(rg.gain,p.rev*.5);set(dg.gain,p.dly);set(d.delayTime,p.dt)};
  update();return{input,comp,update}
}
function source(c,t,node,from){const s=c.createBufferSource();s.buffer=t.buf;s.connect(node);const late=t.start-from;if(late>=0)s.start(late);else if(-late<t.buf.duration)s.start(0,-late);return s}
const duration=()=>Math.max(0,...tracks.map(t=>t.start+t.buf.duration));
const masterP=()=>bypass?NEUTRAL:master;

function init(){if(ac)return;ac=RL.ctx;const m=buildMaster(ac,masterP),an=ac.createAnalyser(),sp=ac.createChannelSplitter(2),L=ac.createAnalyser(),R=ac.createAnalyser();
  an.fftSize=4096;L.fftSize=R.fftSize=2048;m.out.connect(an);an.connect(ac.destination);m.out.connect(sp);sp.connect(L,0);sp.connect(R,1);live={m,an,L,R,ir:impulse(ac)}}
const refresh=()=>{if(!live)return;tracks.forEach(t=>t.n?.update());live.m.update()};
async function play(){if(!tracks.length)return;init();await ac.resume();halt();if(pos>=duration())pos=0;
  for(const t of tracks){t.n=buildTrack(ac,t,live.m.input,live.ir);t.src=source(ac,t,t.n.input,pos)}t0=ac.currentTime-pos;playing=true;$('#play').textContent='Pausar'}
function halt(){tracks.forEach(t=>{if(t.src){try{t.src.stop()}catch{}t.src.disconnect();t.n.input.disconnect();t.n.comp.disconnect();t.src=t.n=null}});playing=false;$('#play').textContent='Tocar'}
const toggle=()=>{if(playing){pos=ac.currentTime-t0;halt()}else play()};

async function render(rate,p){const len=Math.ceil((duration()+2)*rate),c=new OfflineAudioContext(2,len,rate),m=buildMaster(c,()=>p),ir=impulse(c);
  m.out.connect(c.destination);for(const t of tracks)source(c,t,(()=>{const n=buildTrack(c,t,m.input,ir);return n.input})(),0);return c.startRendering()}

/* LUFS integrado (BS.1770, ponderação K aproximada com biquads), com gating */
async function lufs(buf){const c=new OfflineAudioContext(2,buf.length,buf.sampleRate),s=c.createBufferSource(),sh=filt(c,'highshelf',1682),hp=filt(c,'highpass',38,-6);set(sh.gain,4);s.buffer=buf;chain(s,sh,hp,c.destination);s.start();
  const k=await c.startRendering(),n=Math.round(.4*k.sampleRate),step=Math.round(n/4),d=[0,1].map(i=>k.getChannelData(i)),z=[];
  for(let a=0;a+n<=k.length;a+=step){let e=0;for(const x of d)for(let i=a;i<a+n;i++)e+=x[i]*x[i];z.push(e/n)}
  const L=e=>-.691+10*Math.log10(e+1e-12),avg=a=>a.reduce((x,y)=>x+y,0)/(a.length||1),abs=z.filter(e=>L(e)>-70),gate=L(avg(abs))-10;return L(avg(abs.filter(e=>L(e)>gate)))}
async function analyze(buf){const l=buf.getChannelData(0),r=buf.getChannelData(1),N=l.length,a1=1-Math.exp(-2*Math.PI*250/buf.sampleRate),a2=1-Math.exp(-2*Math.PI*4000/buf.sampleRate);
  let peak=0,tp=0,sq=0,clips=0,mid=0,side=0,x1=0,x2=0,bands=[0,0,0];
  for(let i=0;i<N;i++){for(const d of[l,r]){const v=Math.abs(d[i]);peak=Math.max(peak,v);if(v>=.999)clips++;
      if(v>.5&&i>0&&i<N-2){const h=Math.abs((9*(d[i]+d[i+1])-d[i-1]-d[i+2])/16);tp=Math.max(tp,h)}}
    const m=(l[i]+r[i])/2,s=(l[i]-r[i])/2;sq+=(l[i]**2+r[i]**2)/2;mid+=m*m;side+=s*s;x1+=a1*(m-x1);x2+=a2*(m-x2);bands[0]+=x1*x1;bands[1]+=(x2-x1)**2;bands[2]+=(m-x2)**2}
  const tot=bands.reduce((a,b)=>a+b)||1,rms=Math.sqrt(sq/N);
  return{lufs:await lufs(buf),peak:db(peak),tp:db(Math.max(tp,peak)),rms:db(rms),crest:db(peak)-db(rms),clips,width:Math.sqrt(side/(mid||1)),bands:bands.map(b=>100*b/tot)}}
function show(a,title){const f=x=>x.toFixed(1),[g,m,h]=a.bands,tips=[];
  if(g>60)tips.push('Graves dominantes: reduza graves ou use low cut nas guitarras.');if(h<4)tips.push('Poucos agudos: realce suave em High shelf.');if(a.clips)tips.push('Clipping detectado: reduza o ganho dos canais.');if(a.crest<8)tips.push('Dinâmica baixa: comprima menos.');if(a.width<.1)tips.push('Mix quase mono: abra o pan das guitarras.');
  $('#report').textContent=`${title}\nLUFS integrado: ${f(a.lufs)}\nPeak: ${f(a.peak)} dBFS | True peak (estimado): ${f(a.tp)} dBTP\nRMS: ${f(a.rms)} dBFS | Crest factor (dinâmica): ${f(a.crest)} dB\nAmostras clipadas: ${a.clips}\nLargura (S/M): ${a.width.toFixed(2)}\nEnergia: graves ${f(g)}% | médios ${f(m)}% | agudos ${f(h)}%\n${tips.join('\n')}`}
async function busy(label,fn){if(!tracks.length)return $('#status').value='Importe faixas primeiro';const b=document.querySelectorAll('button');b.forEach(x=>x.disabled=true);$('#status').value=label+'…';
  try{await fn();$('#status').value=label+': concluído'}catch(e){$('#status').value='Erro: '+e.message}finally{b.forEach(x=>x.disabled=false)}}
async function autoMaster(){const name=$('#profile').value,[target,ls,bg,hs,thr,ratio,drive,width]=PROFILES[name];
  const dry=await analyze(await render(48000,NEUTRAL)),[g,,h]=dry.bands;
  if(!isFinite(dry.peak)||dry.lufs<-70)throw Error('mix em silêncio');
  Object.assign(master,{ls:g>60?ls-2:ls,bg,hs:h<4?hs+1.5:hs,thr,ratio,drive,width,ceil:-1,push:0});
  let a;for(let i=0;i<3;i++){a=await analyze(await render(48000,master));master.push=Math.max(-12,Math.min(18,+(master.push+target-a.lufs).toFixed(1)))}
  a=await analyze(await render(48000,master));knobs();refresh();show(a,`Masterização "${name}" (alvo ${target} LUFS)`)}

function wav(buf,bits,norm){const ch=[0,1].map(i=>buf.getChannelData(i));let g=1;if(norm){let p=0;for(const d of ch)for(const v of d)p=Math.max(p,Math.abs(v));if(p)g=lin(-1)/p}
  const by=bits/8,size=buf.length*2*by,v=new DataView(new ArrayBuffer(44+size)),str=(o,s)=>[...s].forEach((c,i)=>v.setUint8(o+i,c.charCodeAt(0)));
  str(0,'RIFF');v.setUint32(4,36+size,true);str(8,'WAVEfmt ');v.setUint32(16,16,true);v.setUint16(20,bits==32?3:1,true);v.setUint16(22,2,true);v.setUint32(24,buf.sampleRate,true);v.setUint32(28,buf.sampleRate*2*by,true);v.setUint16(32,2*by,true);v.setUint16(34,bits,true);str(36,'data');v.setUint32(40,size,true);
  let o=44;for(let i=0;i<buf.length;i++)for(const d of ch){let x=d[i]*g;if(bits==32)v.setFloat32(o,x,true);else{x=Math.max(-1,Math.min(1,x));const n=Math.round(x*(x<0?2**(bits-1):2**(bits-1)-1));for(let b=0;b<by;b++)v.setUint8(o+b,n>>(8*b))}o+=by}
  return new Blob([v],{type:'audio/wav'})}

/* Interface */
const el=(tag,props={},...kids)=>{const e=Object.assign(document.createElement(tag),props);e.append(...kids);return e};
function ctl(obj,[k,label,min,max,step]){const out=el('span',{textContent:obj[k]}),i=el('input',{type:'range',min,max,step});i.value=obj[k];i.oninput=()=>{obj[k]=+i.value;out.textContent=i.value;refresh()};
  return el('label',{className:'ctl'+(k=='vol'?' fader':''),title:label},label,out,i)}
const knobs=()=>$('#master').replaceChildren(...MASTER.map(c=>ctl(master,c)));
function draw(t){const c=t.lane,w=c.width=c.clientWidth||600,h=c.height=56,g=c.getContext('2d'),total=Math.max(duration(),30),d=t.buf.getChannelData(0),x0=t.start/total*w,len=Math.max(1,t.buf.duration/total*w),per=d.length/len;
  g.fillStyle='#f28a2e';for(let x=0;x<len;x++){let m=0;for(let i=x*per|0;i<(x+1)*per&&i<d.length;i++)m=Math.max(m,Math.abs(d[i]));g.fillRect(x0+x,28-m*26,1,m*52+1)}g.fillStyle='#e8e4df';g.fillText(t.name,x0+4,11)}
function ui(){
  $('#timeline').replaceChildren(...tracks.map(t=>{t.lane=el('canvas',{className:'lane'});t.lane.onpointerdown=e=>{const x=e.clientX,s=t.start,total=Math.max(duration(),30),w=t.lane.clientWidth;t.lane.setPointerCapture(e.pointerId);
      t.lane.onpointermove=m=>{t.start=Math.max(0,s+(m.clientX-x)/w*total);draw(t)};t.lane.onpointerup=()=>{t.lane.onpointermove=null;tracks.forEach(draw);if(playing){pos=ac.currentTime-t0;play()}}};return t.lane}));
  tracks.forEach(draw);
  $('#mixer').replaceChildren(...tracks.map(t=>{const flag=(k,label)=>{const b=el('button',{textContent:label,className:t[k]?'on':''});b.onclick=()=>{t[k]=!t[k];b.classList.toggle('on');refresh()};return b};
    const name=el('input',{type:'text',value:t.name,ariaLabel:'Nome do canal'});name.onchange=()=>{t.name=name.value;draw(t)};
    const sel=el('select',{},el('option',{value:'',textContent:'Preset…'}),...Object.keys(PRESETS).map(n=>el('option',{textContent:n})));
    sel.onchange=()=>{if(!sel.value)return;Object.assign(t.p,defs(Object.values(FX).flat()),PRESETS[sel.value]);refresh();ui()};
    const del=el('button',{textContent:'Excluir'});del.onclick=()=>{const was=playing;if(was)pos=ac.currentTime-t0;halt();tracks=tracks.filter(x=>x!==t);ui();if(was)play()};
    t.gr=el('meter',{min:0,max:24,value:0,title:'Redução de ganho'});
    return el('div',{className:'strip'},name,sel,flag('mute','M'),flag('solo','S'),flag('inv','Ø'),del,...CH.map(c=>ctl(t.p,c)),t.gr,...Object.entries(FX).map(([n,l])=>el('details',{},el('summary',{textContent:n}),...l.map(c=>ctl(t.p,c)))))}));
}
$('#file').onchange=async e=>{init();for(const f of e.target.files){$('#status').value='Lendo '+f.name;try{const buf=await ac.decodeAudioData(await f.arrayBuffer());tracks.push({name:f.name.replace(/\.\w+$/,''),buf,start:0,p:chDefs(),mute:false,solo:false,inv:false});$('#status').value=f.name+' importada'}catch{$('#status').value='Formato não suportado: '+f.name}}
  e.target.value='';const was=playing;if(was){pos=ac.currentTime-t0;halt()}ui();if(was)play()};
$('#play').onclick=toggle;$('#stop').onclick=()=>{halt();pos=0};
$('#ab').onclick=()=>{bypass=!bypass;$('#ab').textContent='A/B: '+(bypass?'Sem master':'Processado');refresh()};
$('#profile').append(...Object.keys(PROFILES).map(n=>el('option',{textContent:n})));
$('#analyze').onclick=()=>busy('Analisando',async()=>show(await analyze(await render(48000,master)),'Mix com o master atual'));
$('#auto').onclick=()=>busy('Masterizando',autoMaster);
$('#export').onclick=()=>busy('Exportando',async()=>{const blob=wav(await render(+$('#rate').value,master),+$('#bits').value,$('#norm').checked),url=URL.createObjectURL(blob);el('a',{href:url,download:'rockmaster_master.wav'}).click();setTimeout(()=>URL.revokeObjectURL(url),5000)});
$('#save').onclick=()=>{try{localStorage.setItem('rockmaster',JSON.stringify({master,tracks:tracks.map(t=>t.p)}));$('#status').value='Preset salvo'}catch{$('#status').value='Não foi possível salvar'}};
$('#load').onclick=()=>{try{const s=JSON.parse(localStorage.getItem('rockmaster'));if(!s)throw 0;Object.assign(master,s.master);tracks.forEach((t,i)=>Object.assign(t.p,s.tracks[i]));knobs();ui();refresh();$('#status').value='Preset carregado'}catch{$('#status').value='Nenhum preset válido salvo'}};
$('#reset').onclick=()=>{Object.assign(master,defs(MASTER));tracks.forEach(t=>Object.assign(t.p,chDefs()));knobs();ui();refresh()};
addEventListener('keydown',e=>{if(root.hidden||e.target.matches('input,select,button'))return;if(e.code=='Space'){e.preventDefault();toggle()}if(e.code=='KeyB')$('#ab').click()});

function frame(){requestAnimationFrame(frame);if(!live)return;
  if(playing){pos=ac.currentTime-t0;if(pos>duration()+2){halt();pos=0}}
  $('#time').value=`${pos/60|0}:${(pos%60).toFixed(1).padStart(4,'0')}`;tracks.forEach(t=>{if(t.gr)t.gr.value=-(t.n?.comp.reduction||0)});
  const s=$('#spec').getContext('2d'),f=new Uint8Array(live.an.frequencyBinCount);live.an.getByteFrequencyData(f);s.clearRect(0,0,600,180);s.fillStyle='#f28a2e';
  for(let x=0;x<600;x+=3){const hz=20*1000**(x/600);s.fillRect(x,180,2,-f[Math.min(f.length-1,Math.round(hz*4096/ac.sampleRate))]*.7)}
  const L=new Float32Array(2048),R=L.slice();live.L.getFloatTimeDomainData(L);live.R.getFloatTimeDomainData(R);
  const g=$('#scope').getContext('2d');g.fillStyle='#08080acc';g.fillRect(0,0,180,180);g.fillStyle='#f28a2e';let lr=0,ll=0,rr=0,pk=0;
  for(let i=0;i<2048;i++){const a=L[i],b=R[i];lr+=a*b;ll+=a*a;rr+=b*b;pk=Math.max(pk,Math.abs(a),Math.abs(b));g.fillRect(90+(b-a)*60,90-(a+b)*60,1,1)}
  $('#meters').value=`Peak ${db(pk).toFixed(1)} dBFS | RMS ${db(Math.sqrt((ll+rr)/4096)).toFixed(1)} dBFS | Correlação ${(lr/(Math.sqrt(ll*rr)||1)).toFixed(2)}`}
knobs();frame();

RL.stopMaster=()=>{if(playing){pos=ac.currentTime-t0;halt()}};
RL.showMaster=ui;
RL.getMaster=()=>({...master});
RL.setMaster=p=>{Object.assign(master,p);knobs();refresh()};
RL.toMaster=buf=>{init();RL.stopMaster();pos=0;tracks=tracks.filter(t=>!t.daw);tracks.push({name:'Mix da DAW',buf,start:0,p:chDefs(),mute:false,solo:false,inv:false,daw:true});RL.go('master')};

})();

/* ===== DAW E PEDALEIRA ===== */
(()=>{
'use strict';
const root=document.getElementById('m-daw'),$=s=>root.querySelector(s);
const say=t=>$('#msg').textContent=t;
const el=(tag,props={},...kids)=>{const e=Object.assign(document.createElement(tag),props);e.append(...kids);return e};
const AC=RL.ctx;

/* ===== DSP ===== */
const F=(c,type,freq,gain=0,q=.7)=>{const f=c.createBiquadFilter();f.type=type;f.frequency.value=freq;f.gain.value=gain;f.Q.value=q;return f};
const G=(c,v=1)=>{const g=c.createGain();g.gain.value=v;return g};
const series=(...n)=>n.reduce((a,b)=>(a.connect(b),b));
const curve=fn=>Float32Array.from({length:2048},(_,i)=>fn(i/1023.5-1));
const shaper=c=>{const s=c.createWaveShaper();s.oversample='4x';return s};
function impulse(c,sec){const b=c.createBuffer(2,c.sampleRate*sec,c.sampleRate);for(let ch=0;ch<2;ch++){const d=b.getChannelData(ch);for(let i=0;i<d.length;i++)d[i]=(Math.random()*2-1)*Math.pow(1-i/d.length,3)}return b}
let userIR=null;

/* Cada efeito devolve {in,out,set(valores de 0 a 1),stop?} */
function drive(kind){return c=>{
  const i=G(c),hp=F(c,'highpass',kind==='fuzz'?60:120),pre=G(c),ws=shaper(c),tone=F(c,'lowpass',4000),o=G(c);
  series(i,hp,pre,ws,tone,o);
  return{in:i,out:o,set(p){
    pre.gain.value=1+p.gain*(kind==='over'?12:40);
    ws.curve=curve(kind==='over'?x=>Math.tanh(x*2):kind==='dist'?x=>Math.max(-.7,Math.min(.7,x*1.5)):x=>{const y=x+(p.bias-.5)*.6;return Math.sign(y)*(1-Math.exp(-Math.abs(y)*6))-Math.sign(p.bias-.5)*(1-Math.exp(-Math.abs(p.bias-.5)*3.6))});
    tone.frequency.value=800+p.tone*7000;o.gain.value=p.level*.8}}
}}
function amp(voice){return c=>{
  const i=G(c),pre=G(c),ws=shaper(c),b=F(c,'lowshelf',voice.low),m=F(c,'peaking',voice.mid),t=F(c,'highshelf',3000),o=G(c);
  series(i,F(c,'highpass',voice.hp),pre,ws,b,m,t,o);
  ws.curve=curve(x=>Math.tanh(x*voice.hard)+(voice.hard<3?.08*x*x:0));
  return{in:i,out:o,set(p){pre.gain.value=.5+p.gain*voice.gain;b.gain.value=(p.bass-.5)*18;m.gain.value=(p.mid-.5)*18;t.gain.value=(p.treble-.5)*18;o.gain.value=p.master*.7}}
}}
function cab(c){
  const i=G(c),o=G(c);
  if(userIR){const v=c.createConvolver();v.buffer=userIR;series(i,v,o);return{in:i,out:o,set(p){o.gain.value=p.level*1.5}}}
  const lo=F(c,'peaking',110,4,1),pres=F(c,'peaking',2500,3,1),lp=F(c,'lowpass',5000);
  series(i,F(c,'highpass',80),lo,pres,lp,F(c,'lowpass',6500),o);
  return{in:i,out:o,set(p){lp.frequency.value=2500+p.mic*4500;lo.gain.value=p.body*9;o.gain.value=p.level*1.5}}
}
function comp(c){const i=c.createDynamicsCompressor(),o=G(c);i.connect(o);
  return{in:i,out:o,set(p){i.threshold.value=-50*p.thresh;i.ratio.value=1+p.ratio*19;i.attack.value=.001+p.attack*.1;i.release.value=.05+p.release*.6;o.gain.value=.5+p.level*1.5}}}
/* Gate: segue o envelope do sinal só com nós nativos */
function gate(c){
  const i=G(c),o=G(c,0),abs=shaper(c),smooth=F(c,'lowpass',20),sw=shaper(c);
  abs.curve=curve(Math.abs);i.connect(o);series(i,abs,smooth,sw);sw.connect(o.gain);
  return{in:i,out:o,set(p){const th=p.thresh*.08;sw.curve=curve(x=>x>th?1:Math.pow(Math.max(0,x)/(th||1),4))}}
}
function mod(base,depth){return c=>{
  const i=G(c),o=G(c),d=c.createDelay(.05),fb=G(c,0),wet=G(c),lfo=c.createOscillator(),amt=G(c);
  d.delayTime.value=base;i.connect(o);series(i,d,wet,o);series(d,fb,d);series(lfo,amt,d.delayTime);lfo.start();
  return{in:i,out:o,stop:()=>lfo.stop(),set(p){lfo.frequency.value=.1+p.rate*5;amt.gain.value=p.depth*depth;fb.gain.value=p.feedback*.85;wet.gain.value=p.mix}}
}}
function delay(c){
  const i=G(c),o=G(c),d=c.createDelay(2),fb=G(c),tone=F(c,'lowpass',4000),wet=G(c);
  i.connect(o);series(i,d,tone,wet,o);series(tone,fb,d);
  return{in:i,out:o,set(p){d.delayTime.value=.03+p.time*.97;fb.gain.value=p.feedback*.85;tone.frequency.value=800+p.tone*7000;wet.gain.value=p.mix}}
}
function reverb(c){
  const i=G(c),o=G(c),pd=c.createDelay(.3),v=c.createConvolver(),wet=G(c);let last;
  i.connect(o);series(i,pd,v,wet,o);
  return{in:i,out:o,set(p){const s=Math.round((.3+p.decay*5)*10)/10;if(s!==last)v.buffer=impulse(c,last=s);pd.delayTime.value=p.predelay*.2;wet.gain.value=p.mix}}
}

const ampK={gain:.5,bass:.5,mid:.5,treble:.55,master:.5};
const FX={
 mesa:['Amp Mesa Style','#777f8a',amp({hp:80,low:100,mid:550,gain:30,hard:3.5}),ampK],
 vox:['Amp Vox Style','#9b2d30',amp({hp:110,low:200,mid:1500,gain:7,hard:1.8}),ampK],
 orange:['Amp Orange Style','#e8791a',amp({hp:70,low:160,mid:600,gain:18,hard:3}),ampK],
 gate:['Noise Gate','#888',gate,{thresh:.2}],
 comp:['Compressor','#3b8ea5',comp,{thresh:.4,ratio:.2,attack:.1,release:.3,level:.4}],
 over:['Overdrive','#3f9b4f',drive('over'),{gain:.4,tone:.5,level:.6}],
 dist:['Distortion','#e06a1b',drive('dist'),{gain:.6,tone:.5,level:.5}],
 fuzz:['Fuzz','#8c4bb5',drive('fuzz'),{gain:.6,tone:.4,level:.4,bias:.6}],
 clean:['Amp American Clean','#c9c2b0',amp({hp:60,low:150,mid:500,gain:2,hard:1.2}),ampK],
 brit:['Amp British Crunch','#d9a520',amp({hp:90,low:180,mid:800,gain:12,hard:2.5}),ampK],
 high:['Amp High Gain','#d7352b',amp({hp:120,low:110,mid:650,gain:35,hard:4}),ampK],
 cab:['Gabinete','#8a6a4a',cab,{mic:.5,body:.5,level:.6}],
 chorus:['Chorus','#2c75d6',mod(.02,.006),{rate:.2,depth:.5,feedback:0,mix:.5}],
 flanger:['Flanger','#19a89a',mod(.004,.003),{rate:.1,depth:.7,feedback:.6,mix:.6}],
 delay:['Delay','#d6568c',delay,{time:.35,feedback:.35,tone:.5,mix:.3}],
 reverb:['Reverb','#6a7fd6',reverb,{decay:.3,predelay:.1,mix:.25}]
};
const NAMES={gain:'Ganho',tone:'Tom',level:'Volume',bias:'Bias',thresh:'Limiar',ratio:'Razão',attack:'Ataque',release:'Release',bass:'Grave',mid:'Médio',treble:'Agudo',master:'Master',mic:'Brilho mic',body:'Corpo',rate:'Veloc.',depth:'Profund.',feedback:'Repet.',mix:'Mix',time:'Tempo',decay:'Decay',predelay:'Pré-delay'};
const PRESETS={
 'Clean':['comp','clean','cab','chorus','reverb'],
 'Rock clássico':['gate','over','brit','cab','delay','reverb'],
 'Grunge':['gate','fuzz','brit','cab','chorus'],
 'Metal':['gate','over','high','cab','delay'],
 'Sertanejo rock':['comp','over','brit','cab','delay','reverb'],
 'Voz rock':['gate','comp','delay','reverb']
};

/* ===== Cadeia ===== */
let chain=[],live=[];
const make=(type,p)=>({type,on:true,p:{...FX[type][3],...p}});
function build(c,input,output){
  let node=input;const made=[];
  for(const x of chain){const f=FX[x.type][2](c);f.set(x.p);made.push(f);if(x.on){node.connect(f.in);node=f.out}}
  node.connect(output);return made;
}
const fxIn=G(AC),master=AC.createDynamicsCompressor(),an=AC.createAnalyser();
master.threshold.value=-3;master.ratio.value=20;master.attack.value=.002;series(master,an,AC.destination);
function rebuild(){
  live.forEach(f=>{f.stop?.();f.out.disconnect()});fxIn.disconnect();
  live=build(AC,fxIn,master);remember();draw();
}
const remember=()=>localStorage.setItem('rocklab-chain',JSON.stringify(chain));

function knob(x,i,key){
  const k=el('div',{className:'knob',tabIndex:0,role:'slider',ariaLabel:NAMES[key]});
  const set=v=>{x.p[key]=Math.max(0,Math.min(1,v));k.style.setProperty('--a',(x.p[key]*270-135)+'deg');k.setAttribute('aria-valuenow',Math.round(x.p[key]*100));k.title=Math.round(x.p[key]*100)+'%'};
  const change=v=>{set(v);live[i].set(x.p);remember()};
  set(x.p[key]);
  k.onpointerdown=e=>{k.setPointerCapture(e.pointerId);let y=e.clientY;k.onpointermove=m=>{change(x.p[key]+(y-m.clientY)/150);y=m.clientY};k.onpointerup=k.onpointercancel=()=>k.onpointermove=null};
  k.onwheel=e=>{e.preventDefault();change(x.p[key]-Math.sign(e.deltaY)*.02)};
  k.onkeydown=e=>{const d={ArrowUp:.02,ArrowRight:.02,ArrowDown:-.02,ArrowLeft:-.02}[e.key];if(d){e.preventDefault();change(x.p[key]+d)}};
  return el('div',{},k,NAMES[key]);
}
function draw(){
  $('#board').replaceChildren(...chain.map((x,i)=>{
    const btn=(t,label,fn)=>el('button',{textContent:t,title:label,ariaLabel:label,onclick:()=>{fn();rebuild()}});
    const move=d=>{const j=i+d;if(chain[j])[chain[i],chain[j]]=[chain[j],chain[i]]};
    const d=el('div',{className:'pedal'+(x.on?'':' off')},
      el('h3',{},FX[x.type][0],el('span',{className:'led'})),
      el('div',{className:'knobs'},...Object.keys(x.p).map(k=>knob(x,i,k))),
      el('div',{className:'foot'},btn('◀','Mover para trás',()=>move(-1)),btn(x.on?'Desligar':'Ligar','Ligar ou desligar',()=>x.on=!x.on),btn('⧉','Duplicar',()=>chain.splice(i,0,make(x.type,x.p))),btn('✕','Remover',()=>chain.splice(i,1)),btn('▶','Mover para frente',()=>move(1))));
    d.style.setProperty('--c',FX[x.type][1]);return d;
  }));
}

/* ===== Entrada, pistas e transporte ===== */
let stream,micNode,recorder,tracks=[],playing=[],startedAt=0,click;
async function openMic(){
  try{
    stream?.getTracks().forEach(t=>t.stop());micNode?.disconnect();
    const id=$('#dev').value;
    stream=await navigator.mediaDevices.getUserMedia({audio:{deviceId:id?{exact:id}:undefined,echoCancellation:false,noiseSuppression:false,autoGainControl:false}});
    await AC.resume();micNode=AC.createMediaStreamSource(stream);micNode.connect(fxIn);
    const list=(await navigator.mediaDevices.enumerateDevices()).filter(d=>d.kind==='audioinput');
    const cur=stream.getAudioTracks()[0].getSettings().deviceId;
    $('#dev').replaceChildren(...list.map(d=>new Option(d.label||'Entrada',d.deviceId,false,d.deviceId===cur)));
    $('#mic').classList.add('on');say('Entrada ligada.');return true;
  }catch(e){say('Não foi possível abrir a entrada. Permita o microfone e sirva a página por https ou localhost.');return false}
}
async function addTrack(blob,name,opts={}){
  try{const buffer=await AC.decodeAudioData(await blob.arrayBuffer());
    tracks.push({name,blob,buffer,vol:.8,pan:0,mute:false,solo:false,fx:false,...opts});drawTracks();
  }catch{say('Formato de áudio não suportado: '+name)}
}
function mix(c,fxBus,out){
  const solo=tracks.some(t=>t.solo);
  return tracks.map(t=>{
    const s=c.createBufferSource(),g=G(c,(t.mute||(solo&&!t.solo))?0:t.vol),pan=c.createStereoPanner();
    s.buffer=t.buffer;pan.pan.value=t.pan;series(s,g,pan,t.fx?fxBus:out);t.g=c===AC?g:t.g;t.pn=c===AC?pan:t.pn;s.start();return s;
  });
}
function refreshMix(){const solo=tracks.some(t=>t.solo);tracks.forEach(t=>{if(t.g){t.g.gain.value=(t.mute||(solo&&!t.solo))?0:t.vol;t.pn.pan.value=t.pan}})}
function drawTracks(){
  $('#tracks').replaceChildren(...tracks.map((t,i)=>{
    const tog=(key,label)=>{const b=el('button',{textContent:label,className:t[key]?'on':''});b.onclick=()=>{t[key]=!t[key];b.classList.toggle('on');key==='fx'?stopAll():refreshMix()};return b};
    const range=(key,min,label)=>el('label',{},label,el('input',{type:'range',min,max:1,step:.01,value:t[key],oninput:e=>{t[key]=+e.target.value;refreshMix()}}));
    const cv=el('canvas',{width:800,height:64}),x=cv.getContext('2d'),d=t.buffer.getChannelData(0),step=Math.max(1,Math.floor(d.length/800));
    x.fillStyle='#ffb000';for(let px=0;px<800;px++){let m=0;for(let j=px*step;j<(px+1)*step&&j<d.length;j++)m=Math.max(m,Math.abs(d[j]));x.fillRect(px,32-m*31,1,m*62+1)}
    return el('div',{className:'track'},el('div',{className:'bar'},
      el('input',{value:t.name,ariaLabel:'Nome da pista',onchange:e=>t.name=e.target.value}),
      tog('mute','Mute'),tog('solo','Solo'),tog('fx','Pedaleira'),range('vol',0,'Vol '),range('pan',-1,'Pan '),
      el('button',{textContent:'Excluir',onclick:()=>{if(confirm('Excluir a pista?')){stopAll();tracks.splice(i,1);drawTracks()}}})),cv);
  }));
}
async function play(){await AC.resume();stopAll();playing=mix(AC,fxIn,master);startedAt=AC.currentTime}
function stopAll(){playing.forEach(s=>s.stop());playing=[];if(recorder?.state==='recording'){recorder.stop();$('#rec').classList.remove('on')}}
async function record(){
  if(recorder?.state==='recording')return stopAll();
  if(!stream&&!await openMic())return;
  await play();
  const parts=[];recorder=new MediaRecorder(stream);
  recorder.ondataavailable=e=>parts.push(e.data);
  recorder.onstop=()=>addTrack(new Blob(parts,{type:recorder.mimeType}),'Gravação '+(tracks.length+1),{fx:true});
  recorder.start();$('#rec').classList.add('on');say('Gravando o sinal seco. Os efeitos continuam editáveis depois.');
}
function metro(){
  if(click){clearInterval(click);click=null}else{
    AC.resume();let next=AC.currentTime+.05;
    click=setInterval(()=>{while(next<AC.currentTime+.2){const o=AC.createOscillator(),g=G(AC,.2);o.frequency.value=1200;series(o,g,AC.destination);o.start(next);o.stop(next+.03);next+=60/(+$('#bpm').value||120)}},50);
  }
  $('#metro').classList.toggle('on',!!click);
}

/* ===== Exportação e projeto ===== */
function toWav(b){
  const n=b.length,v=new DataView(new ArrayBuffer(44+n*4));
  const str=(o,s)=>[...s].forEach((ch,i)=>v.setUint8(o+i,ch.charCodeAt(0)));
  str(0,'RIFF');v.setUint32(4,36+n*4,true);str(8,'WAVEfmt ');v.setUint32(16,16,true);v.setUint16(20,1,true);v.setUint16(22,2,true);
  v.setUint32(24,b.sampleRate,true);v.setUint32(28,b.sampleRate*4,true);v.setUint16(32,4,true);v.setUint16(34,16,true);str(36,'data');v.setUint32(40,n*4,true);
  const L=b.getChannelData(0),R=b.getChannelData(1);
  for(let i=0;i<n;i++)[L[i],R[i]].forEach((s,c)=>v.setInt16(44+i*4+c*2,Math.max(-1,Math.min(1,s))*32767,true));
  return new Blob([v],{type:'audio/wav'});
}
async function renderMix(){
  const len=Math.max(...tracks.map(t=>t.buffer.duration))+4;
  const c=new OfflineAudioContext(2,Math.ceil(len*AC.sampleRate),AC.sampleRate),out=c.createDynamicsCompressor(),bus=G(c);
  out.threshold.value=-3;out.ratio.value=20;out.attack.value=.002;out.connect(c.destination);
  build(c,bus,out);mix(c,bus,out);return c.startRendering();
}
async function exportMix(){
  if(!tracks.length)return say('Grave ou importe uma pista antes de exportar.');
  say('Renderizando…');
  const a=el('a',{href:URL.createObjectURL(toWav(await renderMix())),download:'rocklab-mix.wav'});a.click();
  setTimeout(()=>URL.revokeObjectURL(a.href),5000);say('Mix exportada.');
}
function db(mode,fn){return new Promise((ok,no)=>{const r=indexedDB.open('rocklab',1);r.onupgradeneeded=()=>r.result.createObjectStore('p');r.onerror=()=>no(r.error);r.onsuccess=()=>{const tx=r.result.transaction('p',mode),q=fn(tx.objectStore('p'));tx.oncomplete=()=>{r.result.close();ok(q.result)};tx.onerror=tx.onabort=()=>no(tx.error)}})}
async function save(){
  try{await db('readwrite',s=>s.put({chain,master:RL.getMaster(),bpm:$('#bpm').value,tracks:tracks.map(({buffer,g,pn,...t})=>t)},'projeto'));say('Projeto salvo neste navegador.')}
  catch{say('Não foi possível salvar. Verifique o espaço disponível.')}
}
async function openProject(){
  try{const p=await db('readonly',s=>s.get('projeto'));if(!p)return say('Nenhum projeto salvo.');
    if(tracks.length&&!confirm('Substituir as pistas atuais?'))return;
    stopAll();tracks=[];chain=p.chain;if(p.master)RL.setMaster(p.master);$('#bpm').value=p.bpm;rebuild();
    for(const{blob,name,...o}of p.tracks)await addTrack(blob,name,o);
    drawTracks();say('Projeto aberto.');
  }catch{say('Não foi possível abrir o projeto.')}
}

/* ===== Interface ===== */
$('#preset').append(new Option('Escolher preset',''),...Object.keys(PRESETS).map(n=>new Option(n)));
$('#add').append(new Option('Adicionar pedal',''),...Object.entries(FX).map(([k,v])=>new Option(v[0],k)));
$('#preset').onchange=e=>{if(e.target.value){chain=PRESETS[e.target.value].map(t=>make(t));rebuild()}};
$('#add').onchange=e=>{if(e.target.value){chain.push(make(e.target.value));e.target.value='';rebuild()}};
$('#ir').onchange=async e=>{try{userIR=await AC.decodeAudioData(await e.target.files[0].arrayBuffer());rebuild();say('IR carregado no gabinete.')}catch{say('Arquivo IR inválido.')}};
$('#imp').onchange=async e=>{for(const f of e.target.files)await addTrack(f,f.name);e.target.value=''};
$('#mic').onclick=openMic;$('#dev').onchange=openMic;$('#rec').onclick=record;$('#play').onclick=play;$('#stop').onclick=stopAll;
$('#metro').onclick=metro;$('#save').onclick=save;$('#open').onclick=openProject;$('#wav').onclick=exportMix;
document.onkeydown=e=>{if(!root.hidden&&e.code==='Space'&&!/INPUT|SELECT|BUTTON/.test(e.target.tagName)){e.preventDefault();playing.length?stopAll():play()}};
const mx=$('#meter').getContext('2d'),buf=new Float32Array(an.fftSize);
(function meter(){an.getFloatTimeDomainData(buf);let p=0;for(const s of buf)p=Math.max(p,Math.abs(s));mx.clearRect(0,0,120,24);mx.fillStyle=p>.9?'#d7352b':'#ffb000';mx.fillRect(0,4,p*120,16);requestAnimationFrame(meter)})();
try{chain=JSON.parse(localStorage.getItem('rocklab-chain')).filter(x=>FX[x.type])}catch{chain=PRESETS['Rock clássico'].map(t=>make(t))}
rebuild();

RL.stopDAW=()=>{if(recorder?.state!=='recording')stopAll()};
RL.addStems=list=>{stopAll();list.forEach(({name,buffer})=>tracks.push({name,blob:toWav(buffer),buffer,vol:.8,pan:0,mute:false,solo:false,fx:false}));drawTracks();say(list.length+' stems adicionadas como pistas.')};
$('#tomaster').onclick=async()=>{if(!tracks.length)return say('Não há pistas para enviar.');say('Renderizando…');RL.toMaster(await renderMix());say('Mix enviada.')};

})();

/* ===== SEPARADOR ===== */
(()=>{
'use strict';
/* ROCKSPLIT AI ENGINE: HTDemucs 6S em ONNX Runtime Web, dentro de um Web Worker. */
const SR = 44100, SEG = 343980;
const MODEL_URL = 'https://huggingface.co/funkzgacilo/audisect/resolve/main/htdemucs_6s_web.onnx';
const ORT = 'https://cdn.jsdelivr.net/npm/onnxruntime-web@1.20.1/dist/';
// index = posição na saída do modelo
const STEMS = [
  {i:3, file:'vocals', name:'Vocal', c:'#ff4d6d'},
  {i:4, file:'guitar', name:'Guitarra / violão', c:'#ff8a1f'},
  {i:2, file:'strings_other', name:'Cordas, synths e outros', c:'#c77dff'},
  {i:5, file:'keys_piano', name:'Piano / teclas', c:'#4cc9f0'},
  {i:1, file:'bass', name:'Baixo', c:'#80ed99'},
  {i:0, file:'drums', name:'Bateria', c:'#ffd166'}
];
const root = document.getElementById('m-split'), $ = id => root.querySelector('#' + id);

/* ---------- Worker ---------- */
function workerMain() {
  let session, device;
  const post = (stage, p, detail) => self.postMessage({type:'progress', stage, p, detail});
  async function loadModel(d) {
    if (d.local) return d.local;
    let cache;
    try { cache = await caches.open('rocksplit'); const hit = await cache.match(d.url); if (hit) return hit.arrayBuffer(); } catch (e) {}
    const res = await fetch(d.url);
    if (!res.ok) throw new Error('Download do modelo falhou (HTTP ' + res.status + ')');
    const total = +res.headers.get('content-length') || 0, reader = res.body.getReader(), parts = [];
    let got = 0;
    for (;;) {
      const {done, value} = await reader.read();
      if (done) break;
      parts.push(value); got += value.length;
      post('3 de 7: carregando modelo de IA', total ? got / total : null, (got / 1048576).toFixed(0) + ' MB baixados');
    }
    const blob = new Blob(parts);
    try { await cache.put(d.url, new Response(blob)); } catch (e) {}
    return blob.arrayBuffer();
  }
  async function create(model, dev) {
    session = await ort.InferenceSession.create(model, {executionProviders:[dev]});
    device = dev;
  }
  self.onmessage = async ({data:d}) => {
    try {
      importScripts(d.ort + 'ort.webgpu.min.js');
      ort.env.wasm.wasmPaths = d.ort;
      post('3 de 7: carregando modelo de IA', null, '');
      const model = await loadModel(d);
      const gpu = d.device === 'auto' && navigator.gpu && await navigator.gpu.requestAdapter();
      try { await create(model, gpu ? 'webgpu' : 'wasm'); }
      catch (e) { if (!gpu) throw e; await create(model, 'wasm'); }
      post('4 de 7: analisando música', null, 'Processador: ' + device);
      const [L, R] = d.audio, N = L.length, SEG = d.seg;
      const hop = Math.round(SEG * (1 - d.overlap));
      const count = Math.max(1, Math.ceil((N - SEG) / hop) + 1);
      const out = Array.from({length:12}, () => new Float32Array(N)), norm = new Float32Array(N);
      for (let k = 0; k < count; k++) {
        post('5 de 7: separando instrumentos', k / count, 'Bloco ' + (k + 1) + ' de ' + count + ' (' + device + ')');
        const start = k * hop, mix = new Float32Array(2 * SEG);
        mix.set(L.subarray(start, start + SEG), 0);
        mix.set(R.subarray(start, start + SEG), SEG);
        const feeds = {[session.inputNames[0]]: new ort.Tensor('float32', mix, [1, 2, SEG])};
        let res;
        try { res = await session.run(feeds); }
        catch (e) {
          if (device !== 'webgpu') throw e;
          await create(model, 'wasm'); res = await session.run(feeds);
        }
        const y = res[session.outputNames[0]].data;
        if (y.length !== 12 * SEG) throw new Error('Saída inesperada do modelo');
        const len = Math.min(SEG, N - start);
        for (let n = 0; n < len; n++) {
          const w = Math.min(n + 1, SEG - n);
          norm[start + n] += w;
          for (let c = 0; c < 12; c++) out[c][start + n] += y[c * SEG + n] * w;
        }
      }
      post('6 de 7: reconstruindo arquivos', null, '');
      for (const a of out) for (let n = 0; n < N; n++) a[n] /= norm[n] || 1;
      self.postMessage({type:'done', out, device}, out.map(a => a.buffer));
    } catch (e) {
      self.postMessage({type:'error', message:String(e && e.message || e)});
    }
  };
}

/* ---------- Estado ---------- */
let ctx, original, fileName = '', worker, started = 0, job = 0;
let channels = [], sources = [], playing = false, offset = 0, t0 = 0, useOriginal = false, mutedAll = false, masterGain, origGain;
const say = t => $('msg').textContent = t;
const clock = s => Math.floor(s / 60) + ':' + String(Math.floor(s % 60)).padStart(2, '0');
const db = v => v > 0 ? (20 * Math.log10(v)).toFixed(1) + ' dBFS' : 'silêncio';

/* ---------- Importação e diagnóstico ---------- */
async function headerRate(file) {
  const v = new DataView(await file.slice(0, 44).arrayBuffer());
  if (v.byteLength < 44) return null;
  if (v.getUint32(0) === 0x52494646 && v.getUint32(12) === 0x666d7420) return v.getUint32(24, true);
  if (v.getUint32(0) === 0x664c6143) return v.getUint32(18) >>> 12;
  return null;
}
async function load(file) {
  if (!file) return;
  if (!/\.(wav|mp3|flac|ogg|m4a|aac)$/i.test(file.name)) return say('Formato não aceito. Use WAV, MP3, FLAC, OGG, M4A ou AAC.');
  if (file.size > 300e6) return say('Arquivo acima de 300 MB. Envie uma versão menor.');
  const id = ++job;
  reset(); say('1 de 7: carregando música…');
  try {
    ctx = ctx || RL.ctx;
    const buf = await ctx.decodeAudioData(await file.arrayBuffer());
    const rate = await headerRate(file);
    if (id !== job) return;
    if (buf.duration > 600) return say('Limite de 10 minutos para não esgotar a memória.');
    original = buf; fileName = file.name.replace(/\.[^.]+$/, '');
    let peak = 0, sum = 0, clip = 0;
    for (let c = 0; c < buf.numberOfChannels; c++) for (const x of buf.getChannelData(c)) {
      const a = Math.abs(x); if (a > peak) peak = a; if (a >= 0.999) clip++; sum += x * x;
    }
    const rms = Math.sqrt(sum / (buf.length * buf.numberOfChannels));
    $('name').textContent = file.name;
    $('meta').textContent = [clock(buf.duration), (file.size / 1048576).toFixed(1) + ' MB', file.name.split('.').pop().toUpperCase(),
      rate ? rate + ' Hz no arquivo' : 'processado em 44100 Hz', buf.numberOfChannels + ' canal(is)',
      'pico ' + db(peak), 'RMS ' + db(rms), clip ? clip + ' amostras no limite (possível clipping)' : 'sem clipping detectado'].join(' | ');
    URL.revokeObjectURL($('preview').src);
    $('preview').src = URL.createObjectURL(file);
    $('info').hidden = false; say('');
    draw($('wave'), buf, '#e3342f');
  } catch (e) { say('Não foi possível decodificar este arquivo neste navegador: ' + e.message); }
}
function draw(canvas, buf, color) {
  const g = canvas.getContext('2d'), {width:w, height:h} = canvas, d = buf.getChannelData(0), step = d.length / w;
  g.clearRect(0, 0, w, h); g.fillStyle = color;
  for (let x = 0; x < w; x++) {
    let m = 0;
    for (let n = Math.floor(x * step); n < (x + 1) * step; n++) m = Math.max(m, Math.abs(d[n] || 0));
    g.fillRect(x, h / 2 - m * h / 2, 1, Math.max(1, m * h));
  }
}

/* ---------- Separação ---------- */
function stopWorker() { if (worker) worker.terminate(); worker = null; }
function reset() {
  stopWorker(); stop(); offset = 0; channels = []; useOriginal = mutedAll = false;
  $('channels').textContent = ''; $('muteAll').classList.remove('on'); $('orig').classList.remove('on');
  $('info').hidden = $('proc').hidden = $('studio').hidden = true;
}
async function separate() {
  stop(); $('preview').pause();
  const id = job, local = $('model').files[0];
  $('info').hidden = true; $('proc').hidden = false;
  $('stage').textContent = '2 de 7: preparando áudio'; $('bar').removeAttribute('value'); say('');
  const L = original.getChannelData(0).slice();
  const R = original.getChannelData(Math.min(1, original.numberOfChannels - 1)).slice();
  const data = {url:MODEL_URL, ort:ORT, seg:SEG, audio:[L, R], overlap:+$('quality').value, device:$('device').value,
    local: local ? await local.arrayBuffer() : null};
  if (id !== job) return;
  const url = URL.createObjectURL(new Blob(['(' + workerMain + ')()'], {type:'text/javascript'}));
  worker = new Worker(url); started = performance.now();
  const fail = m => { stopWorker(); $('proc').hidden = true; $('info').hidden = false; say('Falha na separação: ' + m + '. Tente WebAssembly, um arquivo menor ou o modelo local.'); };
  worker.onerror = e => fail(e.message || 'o worker parou (possível falta de memória)');
  worker.onmessage = ({data:m}) => {
    if (m.type === 'error') return fail(m.message);
    if (m.type === 'progress') {
      $('stage').textContent = m.stage;
      m.p == null ? $('bar').removeAttribute('value') : $('bar').value = m.p;
      const mem = performance.memory ? ' | memória da página: ' + (performance.memory.usedJSHeapSize / 1048576).toFixed(0) + ' MB' : '';
      $('detail').textContent = fileName + ' (' + clock(original.duration) + ') | ' + m.detail + mem;
    } else { stopWorker(); build(m); }
  };
  worker.postMessage(data, [L.buffer, R.buffer]);
}

/* ---------- Estúdio e mixer ---------- */
function build({out, device}) {
  $('stage').textContent = '7 de 7: finalizando';
  $('proc').hidden = true; $('info').hidden = false; $('studio').hidden = false;
  masterGain = ctx.createGain(); masterGain.gain.value = $('master').value; masterGain.connect(ctx.destination);
  origGain = ctx.createGain(); origGain.connect(masterGain);
  channels = STEMS.map(s => {
    const buffer = ctx.createBuffer(2, original.length, SR);
    buffer.copyToChannel(out[s.i * 2], 0); buffer.copyToChannel(out[s.i * 2 + 1], 1);
    const gain = ctx.createGain(), pan = ctx.createStereoPanner(); gain.connect(pan).connect(masterGain);
    const ch = {...s, buffer, gain, pan, vol:1, mute:false, solo:false};
    const el = document.createElement('div'); el.className = 'ch'; el.style.setProperty('--c', s.c);
    el.innerHTML = `<div><h3>♪ ${s.name}</h3><div class="row"><button title="Silenciar">Mute</button><button title="Isolar">Solo</button><button>Download</button></div>
      <label>Volume <input type="range" min="0" max="1.5" step="0.01" value="1"></label><br><label>Pan <input type="range" min="-1" max="1" step="0.05" value="0"></label></div><canvas width="800" height="90"></canvas>`;
    const [m, so, dl] = el.querySelectorAll('button'), [v, p] = el.querySelectorAll('input');
    m.onclick = () => { ch.mute = m.classList.toggle('on'); mix(); };
    so.onclick = () => { ch.solo = so.classList.toggle('on'); mix(); };
    dl.onclick = () => save(wav(buffer), fileName + '_' + s.file + '.wav');
    v.oninput = () => { ch.vol = +v.value; mix(); };
    p.oninput = () => pan.pan.value = +p.value;
    $('channels').append(el); draw(el.querySelector('canvas'), buffer, s.c);
    return ch;
  });
  RL.addStems(channels.map(c => ({name: c.name + ' · ' + fileName, buffer: c.buffer})));
  $('seek').max = original.duration; mix(); tick();
  $('report').textContent = 'HTDemucs 6S em ' + device + ', ' + clock((performance.now() - started) / 1000) +
    ' de processamento. Faixas: 6. O modelo não informa confiança por faixa; ouça cada uma, pois pode haver vazamento entre instrumentos.';
}
function mix() {
  const solo = channels.some(c => c.solo);
  channels.forEach(c => c.gain.gain.value = useOriginal || c.mute || (solo && !c.solo) ? 0 : c.vol);
  if (origGain) origGain.gain.value = useOriginal ? 1 : 0;
  if (masterGain) masterGain.gain.value = mutedAll ? 0 : +$('master').value;
}
const position = () => Math.min(original ? original.duration : 0, playing ? offset + ctx.currentTime - t0 : offset);
function stop() {
  if (playing) offset = position();
  sources.forEach(s => { s.onended = null; s.stop(); }); sources = []; playing = false;
  $('play').textContent = 'Reproduzir';
}
function play() {
  if (!channels.length) return;
  stop(); ctx.resume(); if (offset >= original.duration) offset = 0;
  t0 = ctx.currentTime + 0.05;
  sources = [...channels.map(c => [c.buffer, c.gain]), [original, origGain]].map(([b, node]) => {
    const s = ctx.createBufferSource(); s.buffer = b; s.connect(node); s.start(t0, offset); return s;
  });
  sources[0].onended = () => { stop(); offset = 0; };
  playing = true; $('play').textContent = 'Pausar';
}
function tick() {
  if (!channels.length) return;
  const t = Math.max(0, position());
  $('seek').value = t; $('time').textContent = clock(t) + ' / ' + clock(original.duration);
  requestAnimationFrame(tick);
}

/* ---------- Exportação ---------- */
function wav(buf) {
  const bits = +$('bits').value, bytes = bits / 8, n = buf.length, size = n * 2 * bytes;
  const v = new DataView(new ArrayBuffer(44 + size));
  const str = (o, s) => [...s].forEach((c, i) => v.setUint8(o + i, c.charCodeAt(0)));
  str(0, 'RIFF'); v.setUint32(4, 36 + size, true); str(8, 'WAVEfmt '); v.setUint32(16, 16, true);
  v.setUint16(20, bits === 32 ? 3 : 1, true); v.setUint16(22, 2, true); v.setUint32(24, SR, true);
  v.setUint32(28, SR * 2 * bytes, true); v.setUint16(32, 2 * bytes, true); v.setUint16(34, bits, true);
  str(36, 'data'); v.setUint32(40, size, true);
  const ch = [buf.getChannelData(0), buf.getChannelData(1)];
  let o = 44;
  for (let i = 0; i < n; i++) for (let c = 0; c < 2; c++, o += bytes) {
    if (bits === 32) { v.setFloat32(o, ch[c][i], true); continue; }
    const max = 2 ** (bits - 1) - 1, x = Math.round(Math.max(-1, Math.min(1, ch[c][i])) * max);
    if (bits === 16) v.setInt16(o, x, true);
    else { v.setUint8(o, x & 255); v.setUint8(o + 1, x >> 8 & 255); v.setUint8(o + 2, x >> 16 & 255); }
  }
  return new Blob([v], {type:'audio/wav'});
}
function save(blob, name) {
  const a = document.createElement('a'); a.href = URL.createObjectURL(blob); a.download = name; a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 30000);
}

/* ---------- Eventos ---------- */
$('file').onchange = e => { load(e.target.files[0]); e.target.value = ''; };
$('drop').onkeydown = e => { if (e.key === 'Enter') $('file').click(); };
['dragover','drop','dragleave'].forEach(type => $('drop').addEventListener(type, e => {
  e.preventDefault(); $('drop').classList.toggle('over', type === 'dragover');
  if (type === 'drop') load(e.dataTransfer.files[0]);
}));
$('split').onclick = separate;
$('cancel').onclick = () => { job++; stopWorker(); $('proc').hidden = true; $('info').hidden = false; say('Processamento cancelado.'); };
$('play').onclick = () => playing ? stop() : play();
$('restart').onclick = () => { const was = playing; stop(); offset = 0; if (was) play(); };
$('seek').oninput = e => { const was = playing; stop(); offset = +e.target.value; if (was) play(); };
$('master').oninput = mix;
$('muteAll').onclick = e => { mutedAll = e.target.classList.toggle('on'); mix(); };
$('orig').onclick = e => { useOriginal = e.target.classList.toggle('on'); mix(); };
$('zip').onclick = async () => {
  $('zip').disabled = true; say('Gerando ZIP…');
  try {
    const z = new JSZip();
    channels.forEach(c => z.file(fileName + '_' + c.file + '.wav', wav(c.buffer)));
    save(await z.generateAsync({type:'blob'}), fileName + '_stems.zip'); say('ZIP gerado.');
  } catch (e) { say('Não foi possível gerar o ZIP (memória insuficiente?). Baixe as faixas uma a uma.'); }
  $('zip').disabled = false;
};
document.addEventListener('keydown', e => {
  if (!root.hidden && e.code === 'Space' && channels.length && !/INPUT|BUTTON|SELECT|AUDIO/.test(e.target.tagName)) { e.preventDefault(); $('play').click(); }
});

RL.stopSplit = () => { stop(); $('preview').pause(); };

})();
RL.go('home');
