'use strict';
{
// ===== Ціни: ті самі числа, що на початку скрипта в ../index.html. Змінювати в обох місцях =====
const PRICE={5:780,10:880}, CLINKER=300;              // грн за м², лише панелі; доплата за фактуру під клінкер
const REVEAL={11:140,19:170}, CORNER=30, REVEAL_CLINKER=40; // відкоси: глибина см -> грн за 0,5 м; доплата за кут; доплата під клінкер
const PHONE='+380 68 772 33 20';
// Розміри в метрах
const FACE=.1, KUT=.25;                               // ширина лиця відкосу, ширина кутового елемента
const MAXPX=1800;

const $=i=>document.getElementById(i),fmt=n=>Math.round(n).toLocaleString('uk-UA').replace(/\s/g,'\u00a0'),dec=n=>(Math.round(n*10)/10).toLocaleString('uk-UA');
const clamp=(v,a,b)=>Math.min(b,Math.max(a,v));
const by={},SER={km:'КМ',mn:'МН',kl:'КЛ'};
cat.forEach(([,s,l],i)=>l.forEach(([n,t,c])=>by[s+n]={g:i,c,code:`${SER[s]}-${String(n).padStart(2,0)}`,t}));
const brick=k=>k.startsWith('kl'),full=k=>by[k].code+' '+by[k].t,smp=k=>`s/${k.toUpperCase()}.jpg`;

// ---------- Геометрія: матриця між метрами на стіні й точками фото ----------
function homo(src,dst){const A=[];for(let i=0;i<4;i++){const[x,y]=src[i],[u,v]=dst[i];A.push([x,y,1,0,0,0,-u*x,-u*y,u],[0,0,0,x,y,1,-v*x,-v*y,v])}
 for(let c=0;c<8;c++){let p=c;for(let r=c+1;r<8;r++)if(Math.abs(A[r][c])>Math.abs(A[p][c]))p=r;[A[c],A[p]]=[A[p],A[c]];if(Math.abs(A[c][c])<1e-12)return null;
  for(let r=0;r<8;r++)if(r!==c){const k=A[r][c]/A[c][c];for(let j=c;j<9;j++)A[r][j]-=k*A[c][j]}}
 return[...A.map((r,i)=>r[8]/r[i]),1]}
const ap=(M,[x,y])=>{const w=M[6]*x+M[7]*y+M[8];return[(M[0]*x+M[1]*y+M[2])/w,(M[3]*x+M[4]*y+M[5])/w]};
const quad=w=>[0,1,2,3].map(k=>{const p=w.p.find(p=>p.k===k);return[p.x,p.y]});  // ліво-низ, право-низ, право-верх, ліво-верх
const convex=q=>{let s=0;for(let i=0;i<4;i++){const[a,b,c]=[q[i],q[(i+1)%4],q[(i+2)%4]],z=(b[0]-a[0])*(c[1]-b[1])-(b[1]-a[1])*(c[0]-b[0]);if(Math.abs(z)<4)return false;if(s&&Math.sign(z)!==s)return false;s=Math.sign(z)}return true};
// ширина стіни з перспективи: для звичайної камери телефона фокусна відстань близько 0,75 довшої сторони кадру
function guessW(w){const H=homo([[0,0],[1,0],[1,1],[0,1]],quad(w));if(!H)return 5;const f=.75*Math.max(P.W,P.H),n=c=>Math.hypot((H[c]-H[6+c]*P.W/2)/f,(H[3+c]-H[6+c]*P.H/2)/f,H[6+c]);return clamp(n(0)/n(1)*w.h,.3,40)}
// фронтон (w.ref): довільний контур, що лежить у площині своєї стіни й продовжує її ряди панелей
const base=w=>w.ref?S.walls.find(x=>x.id===w.ref&&!x.ref):w;
const width=w=>w.wm||guessW(w);
function mats(w){w=base(w);if(!w)return null;const q=quad(w);if(!convex(q))return null;const W=width(w),m=[[0,0],[W,0],[W,w.h],[0,w.h]],F=homo(m,q),I=homo(q,m);return F&&I?{F,I,W}:null}
const inside=(pts,x,y)=>{let r=false;for(let i=0,j=pts.length-1;i<pts.length;j=i++){const[a,b]=pts[i],[c,d]=pts[j];if((b>y)!==(d>y)&&x<(c-a)*(y-b)/(d-b)+a)r=!r}return r};
const shoelace=p=>Math.abs(p.reduce((s,[x,y],i)=>{const[a,b]=p[(i+1)%p.length];return s+x*b-a*y},0))/2;
const mid=o=>[(o.p[0][0]+o.p[1][0]+o.p[2][0]+o.p[3][0])/4,(o.p[0][1]+o.p[1][1]+o.p[2][1]+o.p[3][1])/4];
const wallOf=o=>{const[x,y]=mid(o),L=S.walls.filter(w=>inside(w.p.map(p=>[p.x,p.y]),x,y));return L[L.length-1]||S.walls.find(w=>w.id===o.w)||S.walls[0]};
const sizeOf=o=>{const w=wallOf(o),m=w&&mats(w);if(!m)return[1.3,1.5];const q=o.p.map(p=>ap(m.I,p));return[(q[1][0]-q[0][0]+q[2][0]-q[3][0])/2,(q[3][1]-q[0][1]+q[2][1]-q[1][1])/2].map(v=>clamp(Math.abs(v),.1,12))};

// ---------- Стан ----------
let S=null,P=null;     // S: розмітка й кольори (зберігається), P: фото й робочі полотна
let step='w',selW=null,selO=null,arm=null,lastPt=null,part='w',grp=0,brush='smart',bs=34,cmp=false,hist=[],view={s:1,x:0,y:0};
const fresh=()=>({v:1,walls:[],ops:[],soc:.4,sel:{w:'km22',k:'mn60',o:'mn60',s:'mn65'},light:1,shad:.3,t:5,dep:11,more:0,nid:1});
const canvas=(w,h)=>{const c=document.createElement('canvas');c.width=w;c.height=h;return c};
const snap=()=>{hist.push({j:JSON.stringify(S)});if(hist.length>60)hist.shift();$('undo').disabled=false};

// ---------- WebGL: панелі в перспективі стіни ----------
const VS=`#version 300 es
in vec2 p;void main(){gl_Position=vec4(p,0,1);}`,FS=`#version 300 es
precision highp float;precision highp int;out vec4 O;
uniform sampler2D mk,sh,T0,T1,T2,T3;uniform mat3 I,F;uniform vec2 R;uniform vec4 G;uniform vec2 K;uniform vec3 C[4];uniform int kind[4];uniform vec2 L;
float hs(vec2 v){return fract(sin(dot(v,vec2(12.98,78.23)))*43758.5453);}
vec3 smp(int z,vec2 u,vec2 a,vec2 b){return z==0?textureGrad(T0,u,a,b).rgb:z==1?textureGrad(T1,u,a,b).rgb:z==2?textureGrad(T2,u,a,b).rgb:textureGrad(T3,u,a,b).rgb;}
vec2 pr(mat3 M,vec2 q){vec3 v=M*vec3(q,1.);return v.xy/v.z;}
float line(float x,float w,float f){return clamp((w*.5-abs(x))/f+.5,0.,1.)*min(1.,w/f);}
vec2 rev(vec2 s){return texture(mk,pr(F,s)/R).gb;}
vec3 panel(int z,vec2 s,vec2 dx,vec2 dy,vec2 P,float bond,float seed){
 vec2 fw=max(abs(dx)+abs(dy),vec2(1e-4));
 if(kind[z]==2){vec2 k=vec2(4.,2.04);s+=vec2(mod(seed*7.,16.)*.25,mod(seed*5.,12.)*.17);return smp(z,vec2(s.x,-s.y)/k,vec2(dx.x,-dx.y)/k,vec2(dy.x,-dy.y)/k);}
 float row=floor(s.y/P.y);vec2 g=vec2(s.x/P.x+bond*mod(row,2.)*.5,s.y/P.y),n=floor(g),f=g-n;float r=hs(n+vec2(seed*3.7,1.));vec3 col;
 if(kind[z]==0)col=C[z]*(.965+.07*r);
 else{vec2 sg=vec2(r<.5?1.:-1.,fract(r*7.)<.5?1.:-1.),k=vec2(1.,.5),u=vec2(P.x>2.?s.x:f.x*P.x,P.y>2.?s.y:f.y*P.y);
  u=(u-.5*k)*sg+vec2(P.x!=1.?r*3.:0.,0.);col=smp(z,vec2(u.x,-u.y)/k+.5,vec2(dx.x,-dx.y)*sg/k,vec2(dy.x,-dy.y)*sg/k);}
 vec2 e=vec2(P.x>2.?9.:min(f.x,1.-f.x)*P.x,P.y>2.?9.:min(f.y,1.-f.y)*P.y);
 return mix(col,vec3(.84,.83,.8),max(line(e.x,.012,fw.x),line(e.y,.012,fw.y))*.85);}
void main(){
 vec2 q=vec2(gl_FragCoord.x,R.y-gl_FragCoord.y);vec3 m=texture(mk,q/R).rgb;vec3 v=I*vec3(q,1.);
 if(m.r<=0.||v.z<=0.){O=vec4(0);return;}
 vec2 s=v.xy/v.z,dx=pr(I,q+vec2(1,0))-s,dy=pr(I,q+vec2(0,1))-s,fw=max(abs(dx)+abs(dy),vec2(1e-4));
 float W=G.x,H=G.y,soc=G.z,sd=G.w;
 vec3 c=panel(0,s,dx,dy,vec2(1.,.5),1.,sd);
 float below=clamp((H-s.y)/fw.y+.5,0.,1.),cl=K.x*clamp((${KUT}-s.x)/fw.x+.5,0.,1.)*below,cr=K.y*clamp((s.x-W+${KUT})/fw.x+.5,0.,1.)*below,k=max(cl,cr);
 float sha=K.x*step(${KUT},s.x)*(1.-smoothstep(0.,.05,s.x-${KUT}))*below*.4;
 if(k>0.)c=mix(c,panel(1,vec2(cl>cr?s.x:W-s.x,s.y),dx,dy,vec2(9.,.5),0.,sd+3.),k);
 float ps=soc>0.?clamp((soc-s.y)/fw.y+.5,0.,1.):0.;
 if(ps>0.)c=mix(c,panel(3,s-vec2(0.,soc-1.),dx,dy,vec2(1.,.5),0.,sd+5.),ps);
 if(soc>0.)c*=1.+.22*line(s.y-soc+.012,.024,fw.y);
 vec2 g=min(m.gb,1.);float t=max(g.x,g.y);
 float drop=0.;for(int i=1;i<6;i++){vec2 a=rev(s+vec2(-.011,.013)*float(i));drop+=max(a.x,a.y)*.2;}
 sha=max(sha*(1.-ps),drop*.42)*(1.-t);
 if(t>0.)c=mix(c,panel(2,s,dx,dy,g.x>=g.y?vec2(9.,.5):vec2(.5,9.),0.,sd+7.),t);
 vec2 l=texture(sh,q/R).rg*2.;float lum=l.x*mix(1.,l.y,L.y)*L.x;
 c=c*lum*(1.-sha);c=mix(c,1.-exp(-c*1.6),smoothstep(.6,1.4,c));
 O=vec4(clamp(c,0.,1.)*m.r,m.r);}`;
let gl,glc,U={},tx={};
function initGL(){
 glc=canvas(4,4);gl=glc.getContext('webgl2',{antialias:false,alpha:true,premultipliedAlpha:true,preserveDrawingBuffer:true});if(!gl)return false;
 glc.addEventListener('webglcontextlost',e=>e.preventDefault());glc.addEventListener('webglcontextrestored',()=>{tx={};setupGL();P&&P.w.clear();dirty()});setupGL();return true}
function setupGL(){
 const p=gl.createProgram();for(const[t,x]of[[gl.VERTEX_SHADER,VS],[gl.FRAGMENT_SHADER,FS]]){const h=gl.createShader(t);gl.shaderSource(h,x);gl.compileShader(h);gl.attachShader(p,h);if(!gl.getShaderParameter(h,gl.COMPILE_STATUS))console.error(gl.getShaderInfoLog(h))}
 gl.linkProgram(p);gl.useProgram(p);gl.bindBuffer(gl.ARRAY_BUFFER,gl.createBuffer());gl.bufferData(gl.ARRAY_BUFFER,new Float32Array([-1,-1,3,-1,-1,3]),gl.STATIC_DRAW);const l=gl.getAttribLocation(p,'p');gl.enableVertexAttribArray(l);gl.vertexAttribPointer(l,2,gl.FLOAT,false,0,0);
 for(const n of['mk','sh','T0','T1','T2','T3','I','F','R','G','K','C','kind','L'])U[n]=gl.getUniformLocation(p,n);
 ['mk','sh','T0','T1','T2','T3'].forEach((n,i)=>gl.uniform1i(U[n],i));gl.enable(gl.BLEND);gl.blendFunc(gl.ONE,gl.ONE_MINUS_SRC_ALPHA)}
const slot=(n,t)=>{gl.activeTexture(gl.TEXTURE0+n);gl.bindTexture(gl.TEXTURE_2D,t)};
function upload(t,src,mip){t=t||gl.createTexture();slot(7,t);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA8,gl.RGBA,gl.UNSIGNED_BYTE,src);
 const w=mip?gl.REPEAT:gl.CLAMP_TO_EDGE;gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,w);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,w);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,mip?gl.LINEAR_MIPMAP_LINEAR:gl.LINEAR);
 if(mip){gl.generateMipmap(gl.TEXTURE_2D);const x=gl.getExtension('EXT_texture_filter_anisotropic');if(x)gl.texParameterf(gl.TEXTURE_2D,x.TEXTURE_MAX_ANISOTROPY_EXT,8)}return t}
const loadImg=u=>new Promise((ok,no)=>{const i=new Image;i.onload=()=>ok(i);i.onerror=no;i.src=u});
const texture=k=>by[k].c?Promise.resolve(null):tx[k]??=loadImg(`t/${k}.webp`).then(i=>upload(null,i,true)).catch(e=>{delete tx[k];say('Цей колір ще не завантажено. Потрібен інтернет.');return null});

// ---------- Маска стіни й світло з фото ----------
const path=(x,p)=>{x.beginPath();p.forEach(([a,b],i)=>i?x.lineTo(a,b):x.moveTo(a,b));x.closePath()};
const opsOf=w=>S.ops.filter(o=>wallOf(o)===w);
function bands(o,M){const[a,b,c,d]=o.p.map(p=>ap(M.I,p)),F=q=>q.map(p=>ap(M.F,p)),f=FACE;
 return{side:[F([a,d,[d[0]-f,d[1]+f],[a[0]-f,a[1]]]),F([b,c,[c[0]+f,c[1]+f],[b[0]+f,b[1]]])],top:F([d,c,[c[0]+f,c[1]+f],[d[0]-f,d[1]+f]])}}
function buildWall(w,M){
 const c=P.tmp||(P.tmp=canvas(P.W,P.H)),x=c.getContext('2d'),ops=opsOf(w);
 x.globalCompositeOperation='source-over';x.fillStyle='#000';x.fillRect(0,0,P.W,P.H);x.fillStyle='#f00';path(x,w.p.map(p=>[p.x,p.y]));x.fill();
 for(const o of ops){const b=bands(o,M);x.globalCompositeOperation='lighter';x.fillStyle='#0f0';b.side.forEach(p=>{path(x,p);x.fill()});x.fillStyle='#00f';path(x,b.top);x.fill()}
 x.globalCompositeOperation='source-over';x.fillStyle='#000';for(const o of ops){path(x,o.p);x.fill()}
 const old=P.w.get(w.id)||{};old.mk=upload(old.mk,c);
 // світло: найяскравіший канал фото, розмитий усередині стіни (прорізи й стерте не враховуються)
 const k=360/Math.max(P.W,P.H),sw=Math.round(P.W*k),sh=Math.round(P.H*k),s=canvas(sw,sh),y=s.getContext('2d',{willReadFrequently:true});
 y.drawImage(P.photo,0,0,sw,sh);const ph=y.getImageData(0,0,sw,sh);
 y.fillStyle='#000';y.fillRect(0,0,sw,sh);y.save();y.scale(sw/P.W,sh/P.H);y.fillStyle='#fff';path(y,w.p.map(p=>[p.x,p.y]));y.fill();y.fillStyle='#000';y.strokeStyle='#000';y.lineWidth=8/k*.4;for(const o of ops){path(y,o.p);y.fill();y.stroke()}y.restore();
 const e=canvas(sw,sh),z=e.getContext('2d');z.drawImage(P.erase,0,0,sw,sh);z.globalCompositeOperation='source-in';z.fillStyle='#000';z.fillRect(0,0,sw,sh);y.drawImage(e,0,0);
 const mm=y.getImageData(0,0,sw,sh).data,N=sw*sh,A=new Float32Array(N),B=new Float32Array(N),v=[],d=ph.data;
 const cr=[],cb_=[];for(let i=0;i<N;i++)if(mm[i*4]>200){const L=Math.max(d[i*4],d[i*4+1],d[i*4+2],8);v.push(L);cr.push(d[i*4]/L);cb_.push(d[i*4+2]/L)}
 const md=(a,q)=>a.length?a.sort((x,y)=>x-y)[a.length*q|0]:0,med=md(v,.6)||180,mr=md(cr,.5),mb=md(cb_,.5);
 // інший колір (фарба, кущі, антена) не тінь: такі точки пропускаємо, світло там береться із сусідніх
 for(let i=0;i<N;i++)if(mm[i*4]>200){const L=Math.max(d[i*4],d[i*4+1],d[i*4+2],8);if(L<med*.3||Math.abs(d[i*4]/L-mr)>.2||Math.abs(d[i*4+2]/L-mb)>.24)continue;A[i]=L;B[i]=1}
 const blur=(a,r)=>{let s=a,t=new Float32Array(N);for(let n=0;n<2;n++){
   for(let j=0;j<sh;j++){let u=0;for(let i=-r;i<sw;i++){if(i+r<sw)u+=s[j*sw+i+r];if(i-r-1>=0)u-=s[j*sw+i-r-1];if(i>=0)t[j*sw+i]=u/(2*r+1)}}
   const q=new Float32Array(N);for(let i=0;i<sw;i++){let u=0;for(let j=-r;j<sh;j++){if(j+r<sh)u+=t[(j+r)*sw+i];if(j-r-1>=0)u-=t[(j-r-1)*sw+i];if(j>=0)q[j*sw+i]=u/(2*r+1)}}s=q}return s};
 const ca=blur(A,20),cb=blur(B,20),fa=blur(A,2),fb=blur(B,2),out=y.createImageData(sw,sh);
 for(let i=0;i<N;i++){const co=cb[i]>.002?clamp(ca[i]/cb[i]/med,.45,1.5):1,fi=fb[i]>.05?clamp(fa[i]/fb[i]/(co*med),.35,1.7):1;out.data[i*4]=co*127.5;out.data[i*4+1]=fi*127.5;out.data[i*4+3]=255}
 y.putImageData(out,0,0);old.sh=upload(old.sh,s);old.E=clamp(Math.pow(med/205,.6),.55,1.15);old.key=w._k;P.w.set(w.id,old);return old}
let rt=0,busy=false,again=false;
const dirty=()=>{if(!rt)rt=requestAnimationFrame(()=>{rt=0;renderGL()})};
const invalid=()=>{if(P)P.gen++;dirty()};
async function renderGL(){
 if(!P)return;if(busy){again=true;return}busy=true;const me=P;
 try{const Z0=['w','k','o','s'].map(z=>S.sel[z]),zF=S.sel.f||S.sel.w,T0=await Promise.all([...Z0,zF].map(texture));if(P!==me)return;
 if(glc.width!==P.W||glc.height!==P.H){glc.width=P.W;glc.height=P.H}
 gl.viewport(0,0,P.W,P.H);gl.clearColor(0,0,0,0);gl.clear(gl.COLOR_BUFFER_BIT);
 for(const w of S.walls){const M=mats(w);if(!M)continue;const g=w.ref,B=base(w),Z=g?[zF,...Z0.slice(1)]:Z0,T=g?[T0[4],...T0.slice(1,4)]:T0.slice(0,4),col=[];
  Z.forEach(k=>{const c=by[k].c||'#888888';col.push(...[1,3,5].map(j=>parseInt(c.slice(j,j+2),16)/255))});let d=P.w.get(w.id);if(!d||d.gen!==P.gen){d=buildWall(w,M);d.gen=P.gen}
  slot(0,d.mk);slot(1,d.sh);T.forEach((t,i)=>slot(2+i,t));
  const q=quad(B),cx=q.reduce((s,p)=>s+p[0],0)/4,cy=q.reduce((s,p)=>s+p[1],0)/4,sg=Math.sign(M.I[6]*cx+M.I[7]*cy+M.I[8])||1,I=M.I.map(v=>v*sg);
  gl.uniformMatrix3fv(U.I,true,I);gl.uniformMatrix3fv(U.F,true,M.F);gl.uniform2f(U.R,P.W,P.H);gl.uniform4f(U.G,M.W,B.h,g?0:S.soc,B.id);gl.uniform2f(U.K,!g&&w.cl?1:0,!g&&w.cr?1:0);
  gl.uniform3fv(U.C,col);gl.uniform1iv(U.kind,Z.map((k,i)=>by[k].c||!T[i]?0:brick(k)?2:1));gl.uniform2f(U.L,d.E*S.light*1.22,S.shad);gl.drawArrays(gl.TRIANGLES,0,3)}
 for(const id of[...P.w.keys()])if(!S.walls.some(w=>w.id===id)){const d=P.w.get(id);gl.deleteTexture(d.mk);gl.deleteTexture(d.sh);P.w.delete(id)}
 P.lx.globalCompositeOperation='copy';P.lx.drawImage(glc,0,0);P.lx.globalCompositeOperation='source-over';
 P.lx.lineJoin='round';for(const o of S.ops){P.lx.strokeStyle='rgba(20,16,12,.5)';P.lx.lineWidth=Math.max(1.5,P.W/900);path(P.lx,o.p);P.lx.globalCompositeOperation='source-atop';P.lx.stroke()}
 P.lx.globalCompositeOperation='source-over';compose()}
 finally{busy=false;if(again){again=false;dirty()}}}
function compose(){const x=P.sx;x.globalCompositeOperation='copy';x.drawImage(P.layer,0,0);x.globalCompositeOperation='destination-out';x.drawImage(P.erase,0,0);x.globalCompositeOperation='destination-over';x.drawImage(P.photo,0,0);x.globalCompositeOperation='source-over';draw()}

// ---------- Екран ----------
const cv=$('cv'),cx=cv.getContext('2d');let dpr=1,fr=0,vw=0,vh=0,drag=null;
const draw=()=>{if(!fr)fr=requestAnimationFrame(()=>{fr=0;paint()})};
function fit(){const m=step==='w'?.86:1;view.s=Math.min(vw/P.W,vh/P.H)*m;view.x=(vw-P.W*view.s)/2;view.y=(vh-P.H*view.s)/2}
new ResizeObserver(()=>{const r=$('st').getBoundingClientRect();if(!r.width)return;vw=r.width;vh=r.height;dpr=Math.min(2.5,devicePixelRatio||1);cv.width=vw*dpr;cv.height=vh*dpr;if(P){fit();paint()}}).observe($('st'));
const toS=([x,y])=>[x*view.s+view.x,y*view.s+view.y],toP=(x,y)=>[(x-view.x)/view.s,(y-view.y)/view.s];
const pinned=()=>{const L=Math.min(vw,P.W*view.s)*.5,T=Math.min(vh,P.H*view.s)*.5;view.x=clamp(view.x,vw/2-P.W*view.s-L+vw/2-vw/2,vw/2+L);view.y=clamp(view.y,vh/2-P.H*view.s-T,vh/2+T)};
const handles=()=>{ // точки, які можна тягнути
 const H=[];if(step==='w'){const w=S.walls.find(w=>w.id===selW);if(w){w.p.forEach((p,i)=>{const q=w.p[(i+1)%w.p.length];if(toS([p.x,p.y]).map((v,j)=>v-toS([q.x,q.y])[j]).reduce((s,v)=>s+v*v,0)>90*90)H.push({add:i,x:(p.x+q.x)/2,y:(p.y+q.y)/2})});w.p.forEach((p,i)=>H.push({w,i,x:p.x,y:p.y,ex:p.k<0,sm:p.k<0&&!w.ref}))}}
 if(step==='o'){const o=S.ops.find(o=>o.id===selO);if(o)o.p.forEach((p,i)=>H.push({o,i,x:p[0],y:p[1]}))}return H};
function marks(x,k){ // лінії поверх фото; k: товщина
 if(step==='w')for(const w of S.walls){const on=w.id===selW;path(x,w.p.map(p=>[p.x,p.y]));if(on&&!mats(w)){x.fillStyle='rgba(210,40,30,.45)';x.fill()}x.lineWidth=(on?5:3)*k;x.strokeStyle='rgba(20,20,20,.65)';x.stroke();x.lineWidth=(on?3:1.5)*k;x.strokeStyle=on?'#fbb034':'#fff';x.stroke()}
 if(step==='o')for(const o of S.ops){const on=o.id===selO;path(x,o.p);x.lineWidth=(on?5:3)*k;x.strokeStyle='rgba(20,20,20,.65)';x.stroke();x.lineWidth=(on?3:1.5)*k;x.strokeStyle=on?'#fbb034':'#fff';x.stroke()}}
function paint(){if(!P)return;const x=cx;x.setTransform(dpr,0,0,dpr,0,0);x.fillStyle='#181b1c';x.fillRect(0,0,vw,vh);x.save();x.translate(view.x,view.y);x.scale(view.s,view.s);x.imageSmoothingQuality='high';x.drawImage(cmp?P.photo:P.scene,0,0);if(!cmp)marks(x,1/view.s);x.restore();if(cmp)return;
 for(const h of handles()){const[a,b]=toS([h.x,h.y]);x.beginPath();x.arc(a,b,h.add!=null?10:h.sm?10:13,0,7);x.fillStyle=h.add!=null?'rgba(255,255,255,.92)':'#fbb034';x.fill();x.lineWidth=2.5;x.strokeStyle='#23282a';x.stroke();if(h.add!=null){x.beginPath();x.moveTo(a-5,b);x.lineTo(a+5,b);x.moveTo(a,b-5);x.lineTo(a,b+5);x.stroke()}}
 if(drag?.lp){const[a,b]=drag.lp,R=62,[sx,sy]=toS([a,b]),left=sx>vw/2,X=left?R+12:vw-R-12,Y=R+12,z=Math.max(view.s*2.6,.9);
  x.save();x.beginPath();x.arc(X,Y,R,0,7);x.fillStyle='#181b1c';x.fill();x.clip();x.translate(X-a*z,Y-b*z);x.scale(z,z);x.drawImage(drag.br?P.scene:P.photo,0,0);if(!drag.br)marks(x,1/z);x.restore();x.beginPath();x.arc(X,Y,R,0,7);x.lineWidth=4;x.strokeStyle='#fff';x.stroke();
  x.beginPath();if(drag.br)x.arc(X,Y,Math.min(R-4,bs/view.s/2*z),0,7);else{x.moveTo(X-10,Y);x.lineTo(X+10,Y);x.moveTo(X,Y-10);x.lineTo(X,Y+10)}x.lineWidth=2;x.strokeStyle='#e0301e';x.stroke();
  if(drag.br){x.beginPath();x.arc(sx,sy,bs/2,0,7);x.strokeStyle='#fff';x.stroke()}}}

// ---------- Пальці ----------
const pt=new Map();let pinch=null;
const loc=e=>{const r=cv.getBoundingClientRect();return[e.clientX-r.left,e.clientY-r.top]};
function moveOp(o,i,p){const w=wallOf(o),M=w&&mats(w);if(!M||o.free){o.p[i]=p;return}const q=o.p.map(a=>ap(M.I,a)),t=ap(M.I,p),L=i===0||i===3,B=i<2;
 let l=(q[0][0]+q[3][0])/2,r=(q[1][0]+q[2][0])/2,b=(q[0][1]+q[1][1])/2,u=(q[2][1]+q[3][1])/2;if(L)l=Math.min(t[0],r-.15);else r=Math.max(t[0],l+.15);if(B)b=Math.min(t[1],u-.15);else u=Math.max(t[1],b+.15);
 o.p=[[l,b],[r,b],[r,u],[l,u]].map(a=>ap(M.F,a));o.w=w.id}
cv.addEventListener('pointerdown',e=>{if(!P)return;e.preventDefault();cv.setPointerCapture(e.pointerId);const m=loc(e);pt.set(e.pointerId,m);if(!arm&&S.walls.length){hid=true;$('hint').hidden=true}
 if(pt.size===2){if(drag?.br)undoStroke();else if(drag?.moved&&drag.h)refresh();drag=null;const[a,b]=[...pt.values()];pinch={d:Math.hypot(a[0]-b[0],a[1]-b[1]),m:[(a[0]+b[0])/2,(a[1]+b[1])/2],v:{...view}};draw();return}
 if(pt.size>2)return;
 const p=toP(...m);
 if(step==='e'){beginStroke(p);return}
 let best=null,bd=34;for(const h of handles()){const s=toS([h.x,h.y]),d=Math.hypot(s[0]-m[0],s[1]-m[1])+(h.add!=null?6:0);if(d<bd){bd=d;best=h}}
 if(arm)best=null;
 if(best){drag={h:best,off:[best.x-p[0],best.y-p[1]],m,t:e.timeStamp};return}
 const o=step==='o'&&!arm&&S.ops.find(o=>o.id===selO);if(o&&inside(o.p,...p)){drag={o,m,s:p,p0:o.p.map(a=>[...a])};return}
 drag={pan:true,m,v:{...view}}});
cv.addEventListener('pointermove',e=>{if(!pt.has(e.pointerId))return;const m=loc(e);pt.set(e.pointerId,m);
 if(pinch&&pt.size>=2){const[a,b]=[...pt.values()],d=Math.hypot(a[0]-b[0],a[1]-b[1]),c=[(a[0]+b[0])/2,(a[1]+b[1])/2],f=Math.min(vw/P.W,vh/P.H),s=clamp(pinch.v.s*d/pinch.d,f*.55,f*9);view.s=s;view.x=c[0]-(pinch.m[0]-pinch.v.x)*s/pinch.v.s;view.y=c[1]-(pinch.m[1]-pinch.v.y)*s/pinch.v.s;pinned();draw();return}
 if(!drag)return;const p=toP(...m);
 if(drag.br){for(const q of e.getCoalescedEvents?.()||[e]){const l=loc(q);stroke(toP(...l))}compose();return}
 if(!drag.moved){if(Math.hypot(m[0]-drag.m[0],m[1]-drag.m[1])<6)return;drag.moved=true;if(!drag.pan)snap()}
 if(drag.pan){view.x=drag.v.x+m[0]-drag.m[0];view.y=drag.v.y+m[1]-drag.m[1];pinned();draw();return}
 if(drag.o){const o=drag.o,w=wallOf(o),M=w&&mats(w);if(M&&!o.free){const a=ap(M.I,drag.s),b=ap(M.I,p);o.p=drag.p0.map(q=>{const t=ap(M.I,q);return ap(M.F,[t[0]+b[0]-a[0],t[1]+b[1]-a[1]])})}else o.p=drag.p0.map(q=>[q[0]+p[0]-drag.s[0],q[1]+p[1]-drag.s[1]]);draw();return}
 const h=drag.h;let q=[clamp(p[0]+drag.off[0],-P.W*.6,P.W*1.6),clamp(p[1]+drag.off[1],-P.H*.6,P.H*1.6)];
 if(h.add!=null){const w=S.walls.find(w=>w.id===selW);w.p.splice(h.add+1,0,{x:q[0],y:q[1],k:-1});drag.h={w,i:h.add+1}}
 const g=drag.h;if(g.w){let d=12/view.s,hit=false;for(const w of S.walls)if(w!==g.w)for(const c of w.p){const z=Math.hypot(c.x-q[0],c.y-q[1]);if(z<d){d=z;q=[c.x,c.y];hit=true}}
   if(!hit)for(const w of S.walls)if(w!==g.w)w.p.forEach((a,i)=>{const b=w.p[(i+1)%w.p.length],X=b.x-a.x,Y=b.y-a.y,t=clamp(((q[0]-a.x)*X+(q[1]-a.y)*Y)/(X*X+Y*Y||1),0,1),e=[a.x+X*t,a.y+Y*t],z=Math.hypot(e[0]-q[0],e[1]-q[1]);if(z<d*.7){d=z;q=e}});g.w.p[g.i].x=q[0];g.w.p[g.i].y=q[1];lastPt=g.w.p[g.i].k<0?g.i:null}else moveOp(g.o,g.i,q);
 drag.lp=g.w?q:g.o.p[g.i];draw()});
const up=e=>{if(!pt.has(e.pointerId))return;const m=loc(e);pt.delete(e.pointerId);if(pinch){if(!pt.size)pinch=null;drag=null;return}const d=drag;drag=null;if(!d)return;
 if(d.br){endStroke(d);return}if(e.type==='pointercancel'){draw();return}
 if(d.moved){if(!d.pan){refresh()}else draw();return}
 const p=toP(...m); // дотик без руху
 if(d.h){if(d.h.ex){lastPt=d.h.i;panel()}draw();return}
 if(arm){addOp(arm,p);return}
 if(step==='o'){const o=[...S.ops].reverse().find(o=>inside(o.p,...p));if(o||selO){selO=o?.id??null;panel();draw()}}
 if(step==='w'){const w=[...S.walls].reverse().find(w=>inside(w.p.map(a=>[a.x,a.y]),...p));if(w&&w.id!==selW){selW=w.id;lastPt=null;panel();draw()}}};
cv.addEventListener('pointerup',up);cv.addEventListener('pointercancel',up);
cv.addEventListener('wheel',e=>{if(!P)return;e.preventDefault();const m=loc(e),f=Math.min(vw/P.W,vh/P.H),s=clamp(view.s*Math.exp(-e.deltaY*.0015),f*.55,f*9);view.x=m[0]-(m[0]-view.x)*s/view.s;view.y=m[1]-(m[1]-view.y)*s/view.s;view.s=s;pinned();draw()},{passive:false});

// ---------- Пензель «Зайве»: повертає фото там, де панелей бути не може ----------
function beginStroke(p){drag={br:true,lp:p,last:p,old:P.ex.getImageData(0,0,P.W,P.H),x0:1e9,y0:1e9,x1:-1,y1:-1};stroke(p);compose()}
function stroke(p){const l=drag.last,r=Math.max(2,bs/view.s/2),d=Math.hypot(p[0]-l[0],p[1]-l[1]),n=Math.max(1,Math.ceil(d/(r*.3)));for(let i=1;i<=n;i++)stamp(l[0]+(p[0]-l[0])*i/n,l[1]+(p[1]-l[1])*i/n,r);drag.last=drag.lp=p}
function stamp(X,Y,r){const x0=Math.max(0,Math.floor(X-r)),y0=Math.max(0,Math.floor(Y-r)),x1=Math.min(P.W,Math.ceil(X+r)),y1=Math.min(P.H,Math.ceil(Y+r));if(x1<=x0||y1<=y0)return;
 const I=P.ex.getImageData(x0,y0,x1-x0,y1-y0),d=I.data,ph=P.data,smart=brush==='smart',c=Math.max(2,r*.22);let a=0,b=0,g=0,n=0;
 if(smart){for(let y=Math.max(y0,Math.floor(Y-c));y<Math.min(y1,Y+c);y++)for(let x=Math.max(x0,Math.floor(X-c));x<Math.min(x1,X+c);x++){const i=(y*P.W+x)*4;a+=ph[i];b+=ph[i+1];g+=ph[i+2];n++}if(!n)return;a/=n;b/=n;g/=n}
 for(let y=y0;y<y1;y++)for(let x=x0;x<x1;x++){const q=Math.hypot(x-X,y-Y);if(q>r)continue;const j=((y-y0)*(x1-x0)+x-x0)*4+3;let v=clamp((r-q)/Math.max(1,r*.15),0,1);
  if(smart&&q>c){const i=(y*P.W+x)*4,D=Math.abs(ph[i]-a)+Math.abs(ph[i+1]-b)+Math.abs(ph[i+2]-g)+1.4*Math.abs((ph[i]-ph[i+2])-(a-g));v*=clamp((105-D)/35,0,1)}
  d[j]=brush==='back'?Math.min(d[j],255*(1-v)):Math.max(d[j],255*v)}
 P.ex.putImageData(I,x0,y0);drag.x0=Math.min(drag.x0,x0);drag.y0=Math.min(drag.y0,y0);drag.x1=Math.max(drag.x1,x1);drag.y1=Math.max(drag.y1,y1)}
const undoStroke=()=>{P.ex.putImageData(drag.old,0,0);compose()};
function endStroke(d){if(d.x1<0){draw();return}const c=canvas(d.x1-d.x0,d.y1-d.y0);c.getContext('2d').putImageData(d.old,-d.x0,-d.y0);hist.push({c,x:d.x0,y:d.y0});if(hist.length>60)hist.shift();$('undo').disabled=false;P.eraseNew=true;refresh()}
$('undo').onclick=()=>{const h=hist.pop();$('undo').disabled=!hist.length;if(!h)return;if(h.c){P.ex.clearRect(h.x,h.y,h.c.width,h.c.height);P.ex.drawImage(h.c,h.x,h.y);P.eraseNew=true}else{S=JSON.parse(h.j);if(!S.walls.some(w=>w.id===selW))selW=S.walls[0]?.id??null;if(!S.ops.some(o=>o.id===selO))selO=null;lastPt=null}refresh()};

// ---------- Дії ----------
const refresh=()=>{invalid();panel();draw();save()};
function addWall(){snap();const L=S.walls.filter(w=>!w.ref),n=L.length,h=L[n-1]?.h||2.8;let q;
 if(!n)q=[[.22,.72],[.78,.72],[.78,.34],[.22,.34]].map(([a,b])=>[a*P.W,b*P.H]);
 else{const[a,b,c,d]=quad(L.find(w=>w.id===selW)||L[n-1]),right=P.W-Math.max(b[0],c[0])>=Math.min(a[0],d[0]),s=Math.max(70/view.s,(right?P.W-b[0]:a[0])*.7);
  q=right?[b,[b[0]+s,b[1]-s*.08],[c[0]+s,c[1]+s*.08],c]:[[a[0]-s,a[1]-s*.08],a,d,[d[0]-s,d[1]+s*.08]]}
 const w={id:S.nid++,h,p:q.map(([x,y],k)=>({x,y,k})),cl:true,cr:true};S.walls.push(w);selW=w.id;lastPt=null;refresh()}
function addGable(){const L=S.walls.filter(w=>!w.ref),w=L.find(w=>w.id===selW)||L[L.length-1],M=w&&mats(w);if(!M){say('Спершу поставте точки стіни під фронтоном.');return}
 snap();const[,,c,d]=quad(w);let t=ap(M.F,[M.W/2,w.h+M.W*.3]);if(!t.every(isFinite)||t[1]>Math.min(c[1],d[1]))t=[(c[0]+d[0])/2,Math.min(c[1],d[1])-Math.abs(c[0]-d[0])*.3];
 const g={id:S.nid++,ref:w.id,h:w.h,p:[d,c,t].map(([x,y])=>({x,y,k:-1}))};S.walls.push(g);selW=g.id;lastPt=null;refresh()}
// трикутник, складений зі «Стіни» (два кути в одному місці), перетворюємо на фронтон сусідньої стіни
function fixTri(){for(const w of S.walls){if(w.ref||w.p.length!==4)continue;const L=w.p.map((a,i)=>{const b=w.p[(i+1)%4];return Math.hypot(a.x-b.x,a.y-b.y)}),i=L.indexOf(Math.min(...L));if(L[i]>.05*L.reduce((a,b)=>a+b))continue;
 const o=S.walls.find(x=>x!==w&&!x.ref&&mats(x));if(!o||S.walls.some(x=>x.ref===w.id))continue;const a=w.p[i],b=w.p[(i+1)%4];w.p=w.p.filter(p=>p!==b).map(p=>p===a?{x:(a.x+b.x)/2,y:(a.y+b.y)/2,k:-1}:{...p,k:-1});w.ref=o.id;delete w.wm;w.cl=w.cr=false}}
function addOp(kind,p){const w=[...S.walls].reverse().find(w=>inside(w.p.map(a=>[a.x,a.y]),...p)),M=w&&mats(w);if(!M){say('Торкніться всередині позначеної стіни.');return}
 snap();const[u,v]=ap(M.I,p),b=kind==='d'?[.95,2.05]:[1.3,1.4],lo=kind==='d'?Math.max(0,v-1.02):v-.7;
 const o={id:S.nid++,kind,w:w.id,p:[[u-b[0]/2,lo],[u+b[0]/2,lo],[u+b[0]/2,lo+b[1]],[u-b[0]/2,lo+b[1]]].map(a=>ap(M.F,a))};S.ops.push(o);selO=o.id;arm=null;refresh()}

let sayT;let hid=false;function say(t){$('hint').textContent=t;$('hint').hidden=false;clearTimeout(sayT);sayT=setTimeout(hint,4000)}
function hint(){let t='';if(step==='w')t=S.walls.length?'Поставте 4 жовті точки на кути стіни. Для трикутника під дахом є кнопка «+ Фронтон».':'Додайте першу стіну.';if(step==='w'&&S.walls.find(w=>w.id===selW)?.ref)t='Поставте 3 точки на кути фронтону. Плюс на лінії додає ще одну точку.';
 if(step==='o')t=!S.walls.length?'Спершу позначте стіну.':arm?`Торкніться ${arm==='d'?'дверей':'вікна'} на фото.`:selO?'Потягніть точки на кути прорізу.':'Позначте вікна й двері, щоб панелі їх не закривали.';
 if(step==='e')t=brush==='back'?'Ведіть пальцем, щоб повернути панелі.':'Ведіть пальцем по дереву, паркану чи трубі.';
 $('hint').textContent=t;$('hint').hidden=!t||hid&&!arm}
const IC={w:'<path d="M3 20V9l9-5 9 5v11z"/>',o:'<rect x="5" y="3" width="14" height="18"/><path d="M12 3v18M5 11h14"/>',e:'<path d="m7 20-4-4L14 5l6 6-9 9zM9 10l6 6M7 20h13"/>',c:'<path d="M3 5h18v14H3zM3 12h18M9 5v7M15 12v7"/>',p:'<rect x="5" y="3" width="14" height="18" rx="2"/><path d="M9 7h6M9 12h.01M12 12h.01M15 12h.01M9 16h.01M12 16h.01M15 16h.01"/>'};
const TABS=[['w','Стіни'],['o','Вікна'],['e','Зайве'],['c','Кольори'],['p','Ціна']],PART={g:'Готові',w:'Стіни',f:'Фронтон',k:'Кути',o:'Відкоси',s:'Цоколь'};
$('tabs').innerHTML=TABS.map(([k,t])=>`<button role="tab" data-t="${k}"><svg viewBox="0 0 24 24" aria-hidden="true">${IC[k]}</svg>${t}</button>`).join('');
$('tabs').onclick=e=>{const b=e.target.closest('button');if(b)go(b.dataset.t)};
function go(s){const m=(s==='w')!==(step==='w');if(s!==step)hid=false;step=s;$('pn').className='k'+s;arm=null;lastPt=null;if(s==='w'&&!S.walls.some(w=>w.id===selW))selW=S.walls[0]?.id??null;$('bd').scrollTop=0;panel();if(m)fit();draw()}
const pcs=(w,h)=>2*Math.ceil(Math.max(0,h-.15)/.5-1e-6)+Math.ceil(Math.max(0,w-.3)/.5-1e-6);
const word=(n,a,b,c)=>n%10===1&&n%100!==11?a:[2,3,4].includes(n%10)&&![12,13,14].includes(n%100)?b:c;
function calc(){const pr=PRICE[S.t]+(brick(S.sel.w)?CLINKER:0),pf=PRICE[S.t]+(brick(S.sel.f||S.sel.w)?CLINKER:0),A={w:0,f:0},z=w=>w?.ref?'f':'w';
 for(const w of S.walls){const M=mats(w);if(M)A[z(w)]+=shoelace(w.p.map(p=>ap(M.I,[p.x,p.y])))}
 let m=0;for(const o of S.ops){const[a,b]=sizeOf(o);A[z(wallOf(o))]-=a*b;m+=pcs(Math.round(a*20)/20,Math.round(b*20)/20)}
 const r=v=>Math.max(0,Math.round(v*10)/10),same=pr===pf,area=r(same?A.w+A.f:A.w)+(+S.more||0),af=same?0:r(A.f),n=S.ops.length*2,rp=(REVEAL[S.dep]||0)+(brick(S.sel.o)?REVEAL_CLINKER:0),rc=REVEAL[S.dep]?m*rp+n*(rp+CORNER):0,pan=area*pr,fan=af*pf;
 return{area,af,pf,fan,m,n,pr,rc,pan,sum:pan+fan+rc}}
const spin=(id,v,t)=>`<div class="sp"><button data-a="${id}-" aria-label="${t}: менше">−</button><output>${v}</output><button data-a="${id}+" aria-label="${t}: більше">+</button></div>`;
const next=(s,t)=>`<button class="b y" data-a="go${s}">${t}</button>`;
function panel(){if(!S)return;document.querySelectorAll('#tabs button').forEach(b=>b.setAttribute('aria-selected',b.dataset.t===step));hint();let h='';
 if(step==='w'){const w=S.walls.find(w=>w.id===selW);h=`<div class="row"><button class="b${S.walls.length?'':' y'}" data-a="wall">+ Стіна</button>${S.walls.length?'<button class="b" data-a="gable">+ Фронтон</button>'+next('o','Далі'):''}</div>`;
  if(w?.ref)h+=`<div class="row"><button class="ch" data-a="colf">Колір фронтону</button>${lastPt!=null&&w.p.length>3?'<button class="ch" data-a="delp">Прибрати точку</button>':''}<button class="ch" data-a="delw">Видалити фронтон</button></div>`;
  else if(w)h+=`<div class="f"><span>Висота стіни</span>${spin('h',dec(w.h)+' м','Висота стіни')}</div><div class="f"><span>Ширина${w.wm?'':', приблизно'}</span>${spin('wd',dec(width(w))+' м','Ширина стіни')}</div>
  <div class="f"><span>Цоколь</span>${spin('soc',S.soc?Math.round(S.soc*100)+' см':'немає','Цоколь')}</div>
  <div class="row"><button class="ch" data-a="cl" aria-pressed="${!!w.cl}">Кут ліворуч</button><button class="ch" data-a="cr" aria-pressed="${!!w.cr}">Кут праворуч</button>${lastPt!=null&&w.p[lastPt]?.k<0?'<button class="ch" data-a="delp">Прибрати точку</button>':''}<button class="ch" data-a="delw">Видалити стіну</button></div>`}
 if(step==='o'){const o=S.ops.find(o=>o.id===selO),z=o&&sizeOf(o);h=`<div class="row"><button class="b${arm==='v'?' y':''}" data-a="addv"${S.walls.length?'':' disabled'}>+ Вікно</button><button class="b${arm==='d'?' y':''}" data-a="addd"${S.walls.length?'':' disabled'}>+ Двері</button>${S.walls.length?`<button class="b${arm?'':' y'}" data-a="goe">Далі</button>`:next('w','До стін')}</div>`;
  if(o)h+=`<div class="f"><span>${o.kind==='d'?'Двері':'Вікно'}, приблизно</span><b>${dec(z[0])} × ${dec(z[1])} м</b></div><div class="row"><button class="ch" data-a="free" aria-pressed="${!!o.free}">Кожен кут окремо</button><button class="ch" data-a="dup">Ще одне таке</button><button class="ch" data-a="delo">Видалити</button></div>`}
 if(step==='e')h=`<div class="row">${[['smart','Лише схоже'],['all','Усе підряд'],['back','Повернути панелі']].map(([k,t])=>`<button class="ch" data-a="br${k}" aria-pressed="${brush===k}">${t}</button>`).join('')}</div><div class="f"><label for="bs">Розмір пензля</label><input type="range" id="bs" min="10" max="110" value="${bs}"></div><p class="sm">«Лише схоже» стирає колір під пальцем і не чіпає стіну поруч. Двома пальцями фото можна збільшити.</p><div class="row">${next('c','Далі: кольори')}</div>`;
 if(step==='c'){if(part==='f'&&!S.walls.some(w=>w.ref))part='w';h=`<div class="sc" role="radiogroup" aria-label="Частина фасаду">${Object.entries(PART).filter(([k])=>k!=='f'||S.walls.some(w=>w.ref)).map(([k,t])=>`<button class="ch" role="radio" data-part="${k}" aria-checked="${part===k}">${t}</button>`).join('')}</div>`;
  if(part==='g')h+=`<div class="pal set" style="grid-template-columns:repeat(auto-fill,minmax(140px,1fr));margin-top:12px">${SETS.map((s,i)=>`<button data-set="${i}" role="radio" aria-checked="${['w','k','o','s'].every((z,j)=>S.sel[z]===s[j+1])}"><i>${[1,2,4].map(j=>`<b style="${by[s[j]].c?'background:'+by[s[j]].c:`background-image:url(${smp(s[j])})`}"></b>`).join('')}</i>${s[0]}</button>`).join('')}</div>`;
  else h+=`<div class="sc">${cat.map((c,i)=>`<button class="ch" data-g="${i}" aria-pressed="${grp===i}">${c[0]}</button>`).join('')}</div><p class="now">${PART[part]}: ${full(S.sel[part]||S.sel.w)}</p><div class="pal" role="radiogroup" aria-label="Колір">${cat[grp][2].map(([n])=>{const k=cat[grp][1]+n;return`<button role="radio" data-k="${k}" aria-checked="${(S.sel[part]||S.sel.w)===k}"><img src="${smp(k)}" alt="" loading="lazy"><b>${by[k].code}</b>${by[k].t}</button>`}).join('')}</div>`;
  h+=`<div class="f" style="margin-top:14px"><label for="li">Світліше</label><input type="range" id="li" min="60" max="150" value="${S.light*100}"></div><div class="f"><label for="sd">Тіні з фото</label><input type="range" id="sd" min="0" max="100" value="${S.shad*100}"></div>`}
 if(step==='p'){const c=calc();h=S.walls.length?`<div id="sum">${fmt(c.sum)} грн</div><p class="sm" style="margin:2px 0 12px">Приблизно, за розмірами з фото. Без монтажу й доставки.</p>
  <div class="row"><span style="font-weight:600">Утеплювач</span>${[5,10].map(t=>`<button class="ch" data-a="t${t}" aria-pressed="${S.t===t}">${t} см</button>`).join('')}</div>
  <div class="row" style="margin-bottom:8px"><span style="font-weight:600">Глибина відкосу</span>${[11,19,0].map(t=>`<button class="ch" data-a="d${t}" aria-pressed="${S.dep===t}">${t?t+' см':'Інша'}</button>`).join('')}</div>
  <div class="ln"><span>Панелі: ${dec(c.area)} м² × ${fmt(c.pr)} грн</span><b>${fmt(c.pan)} грн</b></div>
  ${c.af?`<div class="ln"><span>Фронтон: ${dec(c.af)} м² × ${fmt(c.pf)} грн</span><b>${fmt(c.fan)} грн</b></div>`:''}
  ${c.m?`<div class="ln"><span>${c.m} ${word(c.m,'відкіс','відкоси','відкосів')} і ${c.n} ${word(c.n,'кут','кути','кутів')} до них</span><b>${c.rc?fmt(c.rc)+' грн':'індивідуально'}</b></div>`:''}
  <div class="f" style="margin-top:12px"><label for="more">Стіни, яких немає на фото, м²</label><input type="number" id="more" inputmode="decimal" min="0" value="${S.more||''}" placeholder="0"></div>
  <p class="sm">Точніше буде, якщо у «Стінах» вказати справжню висоту й ширину.${!brick(S.sel.w)&&(brick(S.sel.k)||brick(S.sel.s))?` Панелі під клінкер на кутах і цоколі дорожчі на ${CLINKER} грн/м², тут це не враховано.`:''}</p>`:`<p style="margin:0 0 12px">Щоб побачити ціну, позначте хоча б одну стіну.</p><div class="row">${next('w','До стін')}</div>`}
 $('bd').innerHTML=h}
$('bd').addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;const D=b.dataset,w=S.walls.find(w=>w.id===selW),o=S.ops.find(o=>o.id===selO),keep=()=>{const s=$('bd').scrollTop,l=[...document.querySelectorAll('.sc')].map(x=>x.scrollLeft);panel();$('bd').scrollTop=s;document.querySelectorAll('.sc').forEach((x,i)=>x.scrollLeft=l[i]||0)};
 if(D.part){part=D.part;if(part!=='g')grp=by[S.sel[part]||S.sel.w].g;keep();return}
 if(D.g){grp=+D.g;keep();return}
 if(D.k){snap();S.sel[part]=D.k;dirty();keep();save();return}
 if(D.set){snap();const s=SETS[D.set];['w','k','o','s'].forEach((z,j)=>S.sel[z]=s[j+1]);delete S.sel.f;dirty();keep();save();return}
 const a=D.a;if(!a)return;
 if(a==='wall')return addWall();if(a==='gable')return addGable();if(a==='colf'){part='f';grp=by[S.sel.f||S.sel.w].g;return go('c')}if(a.startsWith('go'))return go(a.slice(2));
 if(a==='addv'||a==='addd'){arm=arm===a[3]?null:a[3];selO=null;panel();draw();return}
 if(a.startsWith('br')){brush=a.slice(2);panel();return}
 snap();
 if(a==='h-'||a==='h+')w.h=clamp(Math.round((w.h+(a==='h+'?.1:-.1))*10)/10,.5,15);
 if(a==='wd-'||a==='wd+')w.wm=clamp(Math.round((width(w)+(a==='wd+'?.1:-.1))*10)/10,.3,60);
 if(a==='soc-'||a==='soc+')S.soc=clamp(Math.round((S.soc+(a==='soc+'?.1:-.1))*10)/10,0,1.5);
 if(a==='cl')w.cl=!w.cl;if(a==='cr')w.cr=!w.cr;
 if(a==='delp'){w.p.splice(lastPt,1);lastPt=null}
 if(a==='delw'){S.walls=S.walls.filter(x=>x!==w&&x.ref!==w.id);selW=S.walls[S.walls.length-1]?.id??null;lastPt=null}
 if(a==='free')o.free=!o.free;
 if(a==='dup'){const M=mats(wallOf(o));if(M){const[d]=sizeOf(o),q=o.p.map(p=>ap(M.I,p)),s=q[1][0]+d+.4<M.W?d+.4:-d-.4,n={...o,id:S.nid++,p:q.map(p=>ap(M.F,[p[0]+s,p[1]]))};S.ops.push(n);selO=n.id}}
 if(a==='delo'){S.ops=S.ops.filter(x=>x!==o);selO=null}
 if(/^t\d/.test(a))S.t=+a.slice(1);if(/^d\d/.test(a))S.dep=+a.slice(1);
 invalid();keep();draw();save()});
$('bd').addEventListener('input',e=>{const t=e.target;if(t.id==='bs')bs=+t.value;if(t.id==='li'){S.light=t.value/100;dirty();save()}if(t.id==='sd'){S.shad=t.value/100;dirty();save()}if(t.id==='more'){S.more=clamp(parseFloat(t.value.replace(',','.'))||0,0,5000);$('sum').textContent=fmt(calc().sum)+' грн';save()}});
$('bd').addEventListener('change',e=>{if(e.target.id==='more')panel()});
const setCmp=v=>{cmp=v;$('was').classList.toggle('on',v);$('was').setAttribute('aria-pressed',v);$('was').textContent=v?'Стало':'Було';$('hint').hidden=v||!$('hint').textContent;draw()};$('was').onclick=()=>setCmp(!cmp);

// ---------- Сховище на пристрої ----------
const db=()=>db.p??=new Promise((ok,no)=>{const r=indexedDB.open('primirka',1);r.onupgradeneeded=()=>r.result.createObjectStore('p',{keyPath:'id'});r.onsuccess=()=>ok(r.result);r.onerror=()=>no(r.error)});
const tr=async(m,f)=>{const d=await db();return new Promise((ok,no)=>{const t=d.transaction('p',m),r=f(t.objectStore('p'));t.oncomplete=()=>ok(r.result);t.onerror=t.onabort=()=>no(t.error)})};
const blob=(c,t,q)=>new Promise((ok,no)=>c.toBlob(b=>b?ok(b):no(new Error('blob')),t,q));
let sT,chain=Promise.resolve(),warned=false;
const save=()=>{clearTimeout(sT);sT=setTimeout(flush,700)};
function flush(){clearTimeout(sT);sT=0;const p=P,s=S;if(!p)return chain;const json=JSON.stringify(s),nm=p.name;
 return chain=chain.then(async()=>{const er=p.eraseNew||!p.eb;p.eraseNew=false;if(er)p.eb=await blob(p.erase,'image/png');const k=320/Math.max(p.W,p.H),c=canvas(Math.round(p.W*k),Math.round(p.H*k));c.getContext('2d').drawImage(p.scene,0,0,c.width,c.height);
  await tr('readwrite',o=>o.put({id:p.id,name:nm,ts:Date.now(),photo:p.blob,erase:p.eb,thumb:c.toDataURL('image/jpeg',.8),state:json}))}).catch(e=>{console.error(e);if(!warned){warned=true;say('Не вдалося зберегти на цьому пристрої. Надішліть собі готове фото.')}})}
document.addEventListener('visibilitychange',()=>{if(document.hidden&&P&&sT)flush()});

async function open_(rec){
 const src=await createImageBitmap(rec.photo,{imageOrientation:'from-image'}).catch(async()=>{const u=URL.createObjectURL(rec.photo);try{return await loadImg(u)}finally{URL.revokeObjectURL(u)}}),k=rec.state?1:Math.min(1,MAXPX/Math.max(src.width,src.height)),W=Math.round(src.width*k),H=Math.round(src.height*k),mk=()=>canvas(W,H);
 const photo=mk(),x=photo.getContext('2d',{willReadFrequently:true});x.imageSmoothingQuality='high';x.drawImage(src,0,0,W,H);src.close?.();
 const erase=mk(),ex=erase.getContext('2d',{willReadFrequently:true}),layer=mk(),scene=mk();if(rec.erase){const b=await createImageBitmap(rec.erase);ex.drawImage(b,0,0);b.close?.()}
 P&&[...P.w.values()].forEach(d=>{gl.deleteTexture(d.mk);gl.deleteTexture(d.sh)});
 P={id:rec.id,name:rec.name,W,H,photo,erase,ex,layer,lx:layer.getContext('2d'),scene,sx:scene.getContext('2d'),data:x.getImageData(0,0,W,H).data,w:new Map,gen:1,eb:rec.erase,blob:rec.state?rec.photo:await blob(photo,'image/jpeg',.92)};
 S=rec.state?{...fresh(),...JSON.parse(rec.state)}:fresh();fixTri();hist=[];$('undo').disabled=true;selW=S.walls[0]?.id??null;selO=null;arm=null;setCmp(false);$('nm').textContent=P.name;
 $('home').hidden=true;$('ed').hidden=false;$('pn').className=rec.state?'kc':'kw';step=rec.state&&S.walls.length?'c':'w';hid=false;part='w';grp=by[S.sel.w].g;panel();const r=$('st').getBoundingClientRect();vw=r.width;vh=r.height;P.sx.drawImage(photo,0,0);
 if(!S.walls.length){fit();addWall();hist=[];$('undo').disabled=true}else{invalid()}fit();draw()}
async function take(f){if(!f)return;$('off').textContent='Відкриваю фото…';try{const d=new Date;await open_({id:Date.now(),name:d.toLocaleString('uk-UA',{day:'2-digit',month:'2-digit',hour:'2-digit',minute:'2-digit'}),photo:f});navigator.storage?.persist?.();history.pushState({ed:1},'')}catch(e){console.error(e);alertBox('Не вдалося відкрити це фото','Спробуйте інше фото або зробіть знімок екрана цього фото й виберіть його.')}finally{offline()}}
$('cam').onclick=()=>$('fc').click();$('pick').onclick=()=>$('fp').click();for(const i of['fc','fp'])$(i).onchange=e=>{const f=e.target.files[0];take(f);e.target.value=''};
async function home(){const p=P;if(p){if(sT)await flush();else await chain;P=null;S=null}$('ed').hidden=true;$('home').hidden=false;list()}
$('back').onclick=()=>history.state?.ed?history.back():home();addEventListener('popstate',()=>{if($('dlg').open)$('dlg').close();if(P)home()});
const esc=s=>s.replace(/[&<>"]/g,c=>`&#${c.charCodeAt()};`);
async function list(){let L=[];try{L=await tr('readonly',o=>o.getAll())}catch(e){console.error(e)}L.sort((a,b)=>b.ts-a.ts);$('sv').hidden=!L.length;
 $('list').innerHTML=L.map(r=>`<div><button class="o" data-id="${r.id}"><img src="${r.thumb}" alt=""><span>${esc(r.name)}</span></button><button class="x ic" data-del="${r.id}" aria-label="Видалити ${esc(r.name)}"><svg viewBox="0 0 24 24"><path d="M4 7h16M9 7V4h6v3M6 7l1 13h10l1-13"/></svg></button></div>`).join('');
 $('list').onclick=async e=>{const b=e.target.closest('button');if(!b)return;const id=+(b.dataset.id||b.dataset.del),r=L.find(r=>r.id===id);if(b.dataset.id){await open_(r);history.pushState({ed:1},'')}
  else ask(`Видалити «${r.name}»?`,'<p style="margin:0">Фото й розмітка зникнуть із цього пристрою.</p>',[['Видалити',async()=>{await tr('readwrite',o=>o.delete(id));list()}],['Залишити']])}}

// ---------- Вікна поверх ----------
function ask(t,body,acts){const d=$('dlg');d.innerHTML=`<h3>${esc(t)}</h3>${body}${acts.map((a,i)=>`<button class="b${a[2]?' y':''}" data-i="${i}">${a[0]}</button>`).join('')}`;d.onclick=e=>{if(e.target===d){d.close();return}const b=e.target.closest('[data-i]');if(!b)return;const f=acts[b.dataset.i][1];if(!f||f()!==false)d.close()};if(!d.open)d.showModal()}
const alertBox=(t,s)=>ask(t,`<p style="margin:0">${s}</p>`,[['Зрозуміло',null,1]]);
$('nm').onclick=()=>{ask('Назва будинку',`<input type="text" id="ni" maxlength="60" value="${esc(P.name)}">`,[['Зберегти',()=>{P.name=$('ni').value.trim()||P.name;$('nm').textContent=P.name;save()},1]])};
async function picture(two){const w=P.W,h=P.H,side=two&&h>w*.9,g=Math.round(Math.max(w,h)*.008),W=two&&side?w*2+g:w,HH=two&&!side?h*2+g:h,u=Math.max(W,HH)/100,Z=Object.entries({Стіни:'w',Фронтон:'f',Кути:'k',Відкоси:'o',Цоколь:'s'}).filter(([,z])=>z==='w'||z==='f'&&S.sel.f&&S.sel.f!==S.sel.w&&S.walls.some(w=>w.ref)||z==='k'&&S.walls.some(w=>w.cl||w.cr)||z==='o'&&S.ops.length||z==='s'&&S.soc),fs=Math.min(u*2.1,W/32),rows=Math.ceil(Z.length/2),bar=fs*(rows*2.1+4.2),c=canvas(W,Math.round(HH+bar)),x=c.getContext('2d');
 await Promise.all([document.fonts.load('700 20px M','Стіни'),document.fonts.load('700 20px M','012')]).catch(()=>{});const[ic,wm]=await Promise.all([loadImg('f/icon.svg'),loadImg('f/wordmark.png')]);
 x.fillStyle='#23282a';x.fillRect(0,0,c.width,c.height);
 const tag=(t,X,Y)=>{x.font=`800 ${fs*1.15}px M,sans-serif`;const m=x.measureText(t).width;x.fillStyle='#fbb034';x.fillRect(X,Y,m+fs*1.4,fs*2.1);x.fillStyle='#23282a';x.textBaseline='middle';x.fillText(t,X+fs*.7,Y+fs*1.1)};
 if(two){x.drawImage(P.photo,0,0);const X=side?w+g:0,Y=side?0:h+g;x.drawImage(P.scene,X,Y);tag('Було',0,0);tag('Стало',X,Y)}else x.drawImage(P.scene,0,0);
 let y=HH+fs*1.8;x.textBaseline='middle';const sw=fs*2.6;const im=await Promise.all(Z.map(([,z])=>loadImg(smp(S.sel[z]))));
 Z.forEach(([t,z],i)=>{const X=fs*1.2+(i%2)*(W/2-fs*.4),Y=y+(i>>1)*fs*2.1;x.drawImage(im[i],X,Y-fs*.75,sw,fs*1.5);x.fillStyle='#fff';x.font=`700 ${fs}px M,sans-serif`;x.fillText(`${t}: ${full(S.sel[z])}`,X+sw+fs*.6,Y,W/2-sw-fs*2.2)});
 const Y=c.height-fs*1.7,ih=fs*2;x.drawImage(ic,fs*1.2,Y-ih/2,ih,ih);const wh=fs*.95;x.drawImage(wm,fs*3.8,Y-wh/2,wh*302/28,wh);x.font=`700 ${fs*1.1}px M,sans-serif`;x.textAlign='right';x.fillStyle='#fbb034';x.fillText(PHONE,W-fs*1.2,Y);
 return blob(c,'image/jpeg',.9)}
$('send').onclick=async()=>{if(!S.walls.length){say('Спершу позначте стіну.');return}if(rt||busy)await new Promise(r=>setTimeout(r,250));
 const mk=async two=>new File([await picture(two)],two?'termo-stone-bulo-stalo.jpg':'termo-stone.jpg',{type:'image/jpeg'});let two=false,F=await mk(false),url;
 const dl=()=>{const a=document.createElement('a');a.href=URL.createObjectURL(F);a.download=F.name;a.click();setTimeout(()=>URL.revokeObjectURL(a.href),20000)},can=!!navigator.canShare?.({files:[F]});
 const show=()=>{URL.revokeObjectURL(url);url=URL.createObjectURL(F);ask('Готове фото',`<img id="prev" src="${url}" alt="Готове фото з кольорами">`,[[two?'Лише «Стало»':'Поруч «Було» і «Стало»',()=>{two=!two;mk(two).then(f=>{F=f;show()});return false}],...(can?[['Надіслати',()=>{navigator.share({files:[F]}).catch(e=>{if(e.name!=='AbortError')dl()});return false},1]]:[]),['Зберегти на пристрій',()=>{dl();return false},!can],['Закрити']])};show()};

// ---------- Робота без інтернету ----------
async function offline(){if(!('serviceWorker'in navigator)){$('off').textContent='';return}
 try{await navigator.serviceWorker.register('sw.js');await navigator.serviceWorker.ready;const c=await caches.open('primirka-tex-1'),all=Object.keys(by).flatMap(k=>by[k].c?[smp(k)]:[smp(k),`t/${k}.webp`]),have=new Set((await c.keys()).map(r=>r.url)),miss=all.filter(u=>!have.has(new URL(u,location).href));let n=all.length-miss.length,bad=0;
  const tell=()=>$('off').textContent=n<all.length?`Завантажую кольори для роботи без інтернету: ${Math.round(n/all.length*100)} %`:'Працює без інтернету. Фото зберігаються лише на цьому пристрої.';tell();
  if(offline.on)return;offline.on=true;await Promise.all([0,1,2,3].map(async()=>{while(miss.length){const u=miss.shift();try{const r=await fetch(u);if(!r.ok)throw 0;if(!await c.match(u))await c.put(u,r);n++;tell()}catch{bad++}}}));offline.on=false;
  if(bad)$('off').textContent='Не всі кольори завантажено. Відкрийте цю сторінку ще раз, коли буде інтернет.'}catch(e){offline.on=false;console.error(e);$('off').textContent=''}}
if(!initGL())alertBox('Цей браузер не може показати панелі','Оновіть Chrome або Safari й відкрийте сторінку ще раз.');
history.replaceState(null,'');list();offline();
if(location.hash==='#test')window.T={get S(){return S},set S(v){S=v},get P(){return P},go,refresh,take,view};
}
