/* 橋牌至尊：電腦玩家（標準／職業）
   只用該座位看得到的資訊：自己的牌、攤開的夢家、叫牌、所有人出過的牌。
   職業：蒙地卡羅雙明手（隨機假設別人的牌，每種都攤開算最佳打法，取平均最好的）。
   標準：一般打牌原則。
   可在網頁 Worker、網頁主執行緒、Node 測試三種環境使用。 */
(function(root){
'use strict';
const SI={C:0,D:1,H:2,S:3},SC='CDHS';
const cid=c=>SI[c[0]]*13+(+c.slice(1)-2);
const cstr=i=>SC[(i/13)|0]+((i%13)+2);
const suitOf=i=>(i/13)|0,rnk=i=>i%13;
const now=()=>(typeof performance!=='undefined'&&performance.now?performance.now():Date.now());
const pc=x=>{let c=0;while(x){x&=x-1;c++}return c};
let rng=Math.random;
const TIMEOUT={timeout:1};

/* ---------- 雙明手解算器 ----------
   n 手牌依出牌順序編號 0..n-1；side[i] 0＝我方 1＝對方；trump＝王牌花色 0..3 或 -1。
   牌以「有效點數」位元表示（打小時點數已反轉），bit 12 最大。 */
function createSolver(n,side,trump){
  const H=[];for(let i=0;i<n;i++)H.push([0,0,0,0]);
  const TT=new Map();
  const PS=new Int8Array(n*15),PB=new Int8Array(n*15);// 桌上的牌（每墩起點 0）
  function cnt(i){const h=H[i];return pc(h[0])+pc(h[1])+pc(h[2])+pc(h[3])}
  // 局面鍵：每門剩下的牌由大到小，記「誰的」（相對點數，點數本身不重要）
  function key(leader){
    const c=[leader];
    for(let s=0;s<4;s++){
      let code=1;
      for(let b=12;b>=0;b--){const m=1<<b;for(let i=0;i<n;i++)if(H[i][s]&m){code=code*n+i;break}}
      // code < n^14 ≤ 4^14=2^28
      c.push(code&0x3fff,code>>>14);
    }
    return String.fromCharCode.apply(null,c);
  }
  // 先出的人一路兌現大牌，至少拿幾墩（下限）
  function quick(leader){
    const h=H[leader];let q=0;
    let oppTrump=false;
    if(trump>=0)for(let i=0;i<n;i++)if(side[i]!==side[leader]&&H[i][trump])oppTrump=true;
    for(let s=0;s<4;s++){
      const mine=h[s];if(!mine)continue;
      let others=0,maxOpp=0,minOppT=99;
      for(let i=0;i<n;i++){if(i===leader)continue;others|=H[i][s];
        if(side[i]!==side[leader]){const l=pc(H[i][s]);if(l>maxOpp)maxOpp=l;if(trump>=0&&s!==trump&&H[i][trump]&&l<minOppT)minOppT=l}}
      let t=0;for(let b=12;b>=0;b--){const m=1<<b;if(mine&m)t++;else if(others&m)break}
      if(!t)continue;
      const len=pc(mine);
      let w=t;
      if(t>=maxOpp&&!(others&~((1<<13)-1))){// 對方跟完後，剩下的小牌也贏（夥伴的牌可能更大，不算）
        let partnerBig=false;for(let i=0;i<n;i++)if(i!==leader&&side[i]===side[leader]){/*夥伴可讓*/}
        let oppHigh=false;for(let i=0;i<n;i++)if(side[i]!==side[leader]&&H[i][s])oppHigh=true;
        if(t>=maxOpp)w=len;
      }
      if(trump>=0&&s!==trump&&oppTrump)w=Math.min(w,minOppT);
      q+=w;
    }
    return q;
  }
  // 某一方手上「比對方所有王牌都大」的王牌：每張出手必贏，同一手的分在不同墩
  function topTrumps(sd){
    let opp=0;for(let i=0;i<n;i++)if(side[i]!==sd)opp|=H[i][trump];
    const top=opp?31-Math.clz32(opp):-1;let g=0;
    for(let i=0;i<n;i++)if(side[i]===sd){const c=pc(H[i][trump]>>(top+1));if(c>g)g=c}
    return g;
  }
  function winIdx(d0,d1){let w=d0;for(let i=d0+1;i<d1;i++){if(PS[i]===PS[w]){if(PB[i]>PB[w])w=i}else if(PS[i]===trump)w=i}return w}
  function moves(p,d0,d1,best){
    const out=[];
    const led=d1>d0?PS[d0]:-1;
    const s0=(led>=0&&H[p][led])?led:-1;
    for(let s=0;s<4;s++){
      if(s0>=0&&s!==s0)continue;
      const mine=H[p][s];if(!mine)continue;
      let all=0;for(let i=0;i<n;i++)all|=H[i][s];
      for(let d=d0;d<d1;d++)if(PS[d]===s)all|=1<<PB[d];
      let run=false;
      for(let b=12;b>=0;b--){
        const m=1<<b;if(!(all&m))continue;
        if(mine&m){if(!run){out.push(s*16+b);run=true}}else run=false;
      }
    }
    if(d1>d0){
      const w=winIdx(d0,d1),ws=PS[w],wb=PB[w],ours=side[(p+n-(d1-d0)+ (w-d0))%n]===side[p];
      const beats=m=>{const s=m>>4,b=m&15;return s===ws?b>wb:(s===trump&&ws!==trump)};
      if(ours)out.sort((x,y)=>(x&15)-(y&15));
      else out.sort((x,y)=>{const bx=beats(x),by=beats(y);if(bx!==by)return bx?-1:1;return bx?(x&15)-(y&15):(x&15)-(y&15)});
    }else{
      out.sort((x,y)=>(y&15)-(x&15));
      if(best>=0){const i=out.indexOf(best);if(i>0){out.splice(i,1);out.unshift(best)}}
    }
    return out;
  }
  let nodes=0,deadline=0;
  function bound(leader,alpha,beta,base){
    const rem=cnt(leader);if(!rem)return 0;
    if((++nodes&2047)===0&&deadline&&now()>deadline)throw TIMEOUT;
    if(rem===1){// 最後一墩直接算
      for(let i=0;i<n;i++){const p=(leader+i)%n,h=H[p];const s=h[0]?0:h[1]?1:h[2]?2:3;PS[base+i]=s;PB[base+i]=31-Math.clz32(h[s])}
      const w=winIdx(base,base+n);return side[(leader+w-base)%n]===0?1:0;
    }
    const k=key(leader),e=TT.get(k);
    let lo=0,hi=rem,bm=-1;if(e){lo=e[0];hi=e[1];bm=e[2]}
    else{
      const q=Math.min(quick(leader),rem);if(side[leader]===0){if(q>lo)lo=q}else if(rem-q<hi)hi=rem-q;
      if(trump>=0){const g0=topTrumps(0),g1=topTrumps(1);if(g0>lo)lo=g0;if(rem-g1<hi)hi=rem-g1}
      if(lo>hi)lo=hi;
    }
    if(lo>=beta)return lo;if(hi<=alpha)return hi;if(lo===hi)return lo;
    const a0=Math.max(alpha,lo),b0=Math.min(beta,hi);
    const r=trick(leader,base,base,a0,b0,bm);
    const v=r[0];
    if(v<=a0)hi=v;else if(v>=b0)lo=v;else lo=hi=v;
    if(TT.size>2000000)TT.clear();
    TT.set(k,[lo,hi,r[1]>=0?r[1]:bm]);
    return v;
  }
  const RET=[0,-1];
  function trick(leader,d0,d1,alpha,beta,bm){
    const pos=d1-d0;
    if(pos===n){const w=winIdx(d0,d1),wp=(leader+(w-d0))%n,add=side[wp]===0?1:0;RET[0]=add+bound(wp,alpha-add,beta-add,d1);RET[1]=-1;return RET}
    const p=(leader+pos)%n,max=side[p]===0;
    let best=max?-1:99,bestM=-1;
    for(const m of moves(p,d0,d1,pos===0?bm:-1)){
      const s=m>>4,b=m&15;
      H[p][s]^=1<<b;PS[d1]=s;PB[d1]=b;
      const v=trick(leader,d0,d1+1,alpha,beta,-1)[0];
      H[p][s]^=1<<b;
      if(max){if(v>best){best=v;bestM=m}if(best>alpha)alpha=best}else{if(v<best){best=v;bestM=m}if(best<beta)beta=best}
      if(alpha>=beta)break;
    }
    RET[0]=best;RET[1]=bestM;return RET;
  }
  return {H,TT,get nodes(){return nodes},set deadline(t){deadline=t},
    // 從目前局面（leader 先出、桌上已有 pl=[{s,b}...]）算我方還能拿幾墩；給 lo,hi 時是窗口搜尋
    value(leader,pl,lo,hi){for(let i=0;i<pl.length;i++){PS[i]=pl[i].s;PB[i]=pl[i].b}return trick(leader,0,pl.length,lo==null?-1:lo,hi==null?99:hi,-1)[0]},
  };
}

/* ---------- 出牌：共用 ----------
   位置（pos）＝出牌順序 order 的索引；牌用「花色 s、有效點數 b（bit 12 最大）」表示。 */
const lowBit=m=>31-Math.clz32(m&-m),highBit=m=>31-Math.clz32(m);
function trickWin(tr,trump){let w=0;for(let i=1;i<tr.length;i++){const a=tr[w],c=tr[i];if(c.s===a.s){if(c.b>a.b)w=i}else if(c.s===trump)w=i}return w}
/* 標準打法：my＝自己的牌，rest＝別人還沒出的牌（不分是誰的），tr＝桌上的牌 */
function hpick(my,rest,tr,same,trump,declMine,n){
  const pos=tr.length;
  const top=(s,b)=>!(rest[s]>>(b+1));
  if(!pos){
    if(trump>=0&&declMine&&pc(my[trump])>=3&&rest[trump]){const h=highBit(my[trump]);return trump*16+(top(trump,h)?h:lowBit(my[trump]))}
    let best=-1;
    for(let s=0;s<4;s++)if(s!==trump&&my[s]){const h=highBit(my[s]);if(top(s,h)&&(best<0||h>(best&15)))best=s*16+h}
    if(best>=0)return best;
    let bs=-1,bl=0;for(let s=0;s<4;s++)if(s!==trump){const l=pc(my[s]);if(l>bl){bl=l;bs=s}}
    if(bs>=0)return bs*16+lowBit(my[bs]);
    return trump*16+lowBit(my[trump]);
  }
  const wi=trickWin(tr,trump),w=tr[wi],pw=same(w.p),led=tr[0].s;
  if(my[led]){
    if(pw)return led*16+lowBit(my[led]);
    const win=w.s===led?my[led]&~((1<<(w.b+1))-1):0;
    if(!win)return led*16+lowBit(my[led]);
    if(pos===n-1)return led*16+lowBit(win);
    const rh=rest[led]?highBit(rest[led]):-1,sure=win&~((1<<(rh+1))-1);
    if(sure)return led*16+lowBit(sure);
    return led*16+(pos>=2?highBit(my[led]):lowBit(my[led]));
  }
  if(!pw&&trump>=0&&my[trump]){
    if(w.s!==trump)return trump*16+lowBit(my[trump]);
    const m=my[trump]&~((1<<(w.b+1))-1);if(m)return trump*16+lowBit(m);
  }
  let best=-1,bv=99,bestTop=-1,btv=99;
  for(let s=0;s<4;s++){if(s===trump||!my[s])continue;const l=lowBit(my[s]);
    if(!top(s,l)){if(l<bv){bv=l;best=s*16+l}}else if(l<btv){btv=l;bestTop=s*16+l}}
  if(best>=0)return best;if(bestTop>=0)return bestTop;
  return trump*16+lowBit(my[trump]);
}
/* 從目前局面用標準打法打完，回傳 sd 方（0）拿到的墩數 */
function rollout(H,n,sd,trump,declPos,leader,tr0){
  let tr=tr0.slice(),lead=leader,got=0;
  const rest=[0,0,0,0];
  for(;;){
    while(tr.length<n){
      const p=(lead+tr.length)%n;
      for(let s=0;s<4;s++){let r=0;for(let q=0;q<n;q++)if(q!==p)r|=H[q][s];rest[s]=r}
      if(!(H[p][0]|H[p][1]|H[p][2]|H[p][3]))return got;
      const m=hpick(H[p],rest,tr,q=>sd[q]===sd[p],trump,declPos[p],n),s=m>>4,b=m&15;
      H[p][s]^=1<<b;tr.push({p,s,b});
    }
    const w=tr[trickWin(tr,trump)].p;if(sd[w]===0)got++;lead=w;tr=[];
  }
}
/* 整理出這個座位知道的一切 */
function playState(info){
  const c=info.contract,low=c.strain==='L',trump=SI[c.strain]!=null?SI[c.strain]:-1;
  const er=i=>low?12-rnk(i):rnk(i);
  const order=info.order,n=order.length,pos=h=>order.indexOf(h);
  const sideOf=h=>c.side.includes(h)?0:1,mySide=sideOf(info.playHand);
  const sd=order.map(h=>sideOf(h)===mySide?0:1);
  const declPos=order.map(h=>sideOf(h)===0);
  const me=pos(info.playHand);
  const gone=new Set();
  for(const e of info.log||[])if(e.c)gone.add(cid(e.c));
  for(const t of info.trick||[])gone.add(cid(t.c));
  const known={};
  known[pos(info.me)]=info.hand.map(cid);
  if(info.dummy&&pos(3)>=0)known[pos(3)]=info.dummy.map(cid);
  const used=new Set(gone);for(const k in known)for(const i of known[k])used.add(i);
  const pool=[];for(let i=0;i<52;i++)if(!used.has(i))pool.push(i);
  const unk=[];for(let k=0;k<n;k++)if(!known[k])unk.push(k);
  const cnt=order.map(h=>info.counts[h]);
  if(unk.length===1){known[unk[0]]=pool.slice();unk.length=0;pool.length=0}
  // 缺門：沒跟出領出的花色
  const voids=order.map(()=>0);
  const plays=(info.log||[]).filter(e=>e.c&&e.ph==='play');
  const tricks=[];for(let i=0;i+n<=plays.length;i+=n)tricks.push(plays.slice(i,i+n));
  if(info.trick&&info.trick.length)tricks.push(info.trick);
  for(const t of tricks){const led=SI[t[0].c[0]];for(const e of t.slice(1))if(SI[e.c[0]]!==led)voids[pos(e.h)]|=1<<led}
  // 叫牌推論（軟條件）：叫過的花色通常 ≥4 張
  const likes=order.map(()=>[]);
  for(const b of info.bids||[])if(b.b!=='P'&&SI[b.b[1]]!=null&&pos(b.p)>=0)likes[pos(b.p)].push(SI[b.b[1]]);
  const tr=(info.trick||[]).map(t=>{const i=cid(t.c);return {p:pos(t.h),s:suitOf(i),b:er(i)}});
  const leader=tr.length?tr[0].p:me;
  const ds=c.side.reduce((a,h)=>a+(info.won[h]||0),0),tot=info.won.reduce((a,b)=>a+b,0);
  const target=Math.max(1,mySide===0?c.need-ds:(14-c.need)-(tot-ds));
  const hand=known[me];
  return {c,trump,er,order,n,sd,declPos,me,known,pool,unk,cnt,voids,likes,tr,leader,target,hand,gone};
}
function masksOf(ids,er){const m=[0,0,0,0];for(const i of ids)m[suitOf(i)]|=1<<er(i);return m}
function heurPlay(info){
  const S=playState(info),my=masksOf(S.hand,S.er);
  const rest=[0,0,0,0];
  for(let i=0;i<52;i++)if(!S.gone.has(i)&&!S.hand.includes(i))rest[suitOf(i)]|=1<<S.er(i);
  const m=hpick(my,rest,S.tr,q=>S.sd[q]===S.sd[S.me],S.trump,S.declPos[S.me],S.n);
  return toId(S,m>>4,m&15);
}
function toId(S,s,b){for(let r=0;r<13;r++){const i=s*13+r;if(S.er(i)===b)return i}return -1}
function sampleUnknown(S,strict){
  const {unk,pool,cnt,voids,likes}=S;
  if(!unk.length)return {};
  for(let tries=0;tries<50;tries++){
    const p=pool.slice();for(let i=p.length-1;i>0;i--){const j=(rng()*(i+1))|0;const t=p[i];p[i]=p[j];p[j]=t}
    const res={},need={};for(const k of unk){res[k]=[];need[k]=cnt[k]}
    // 限制多的牌先放
    const nOK=c=>{let x=0;for(const k of unk)if(!(voids[k]>>suitOf(c)&1))x++;return x};
    p.sort((a,b)=>nOK(a)-nOK(b));
    let ok=true;
    for(const c of p){
      let tot=0;for(const k of unk)if(res[k].length<need[k]&&!(voids[k]>>suitOf(c)&1))tot+=need[k]-res[k].length;
      if(!tot){ok=false;break}
      let x=rng()*tot,pick=-1;
      for(const k of unk)if(res[k].length<need[k]&&!(voids[k]>>suitOf(c)&1)){x-=need[k]-res[k].length;pick=k;if(x<=0)break}
      res[pick].push(c);
    }
    if(!ok)continue;
    if(strict&&tries<35){let good=true;for(const k of unk)for(const s of likes[k])if(res[k].filter(i=>suitOf(i)===s).length<Math.min(4,cnt[k]))good=false;if(!good)continue}
    return res;
  }
  return null;
}
/* 職業打法：
   1) 假設很多種別人的牌，每張候選牌都用標準打法打完，看能不能達成目標；
   2) 牌少時（或 2 人局知道全部牌）改用雙明手精算，取各種假設下最常達成目標的那張。 */
function proPlay(info,budget){
  const S=playState(info),{n,sd,trump,er,me,tr,leader,target,hand}=S;
  const legal=(()=>{if(tr.length){const led=tr[0].s,fl=hand.filter(i=>suitOf(i)===led);if(fl.length)return fl}return hand.slice()})();
  if(legal.length===1)return legal[0];
  // 候選：同花色中間沒有別人的牌（含桌上的牌）就是等值，只留一張
  const sep=[0,0,0,0];for(const i of S.pool)sep[suitOf(i)]|=1<<er(i);
  for(const k in S.known)if(+k!==me)for(const i of S.known[k])sep[suitOf(i)]|=1<<er(i);
  for(const t of tr)sep[t.s]|=1<<t.b;
  const myM=masksOf(hand,er),cands=[];
  for(let s=0;s<4;s++){
    if(!legal.some(i=>suitOf(i)===s))continue;
    let run=false;
    for(let b=12;b>=0;b--){if(myM[s]>>b&1){if(!run){cands.push(s*16+b);run=true}}else if(sep[s]>>b&1)run=false}
  }
  const heur=heurPlay(info),hm=suitOf(heur)*16+er(heur);
  // 標準打法的牌所屬的等值組
  const repOf=m=>{const s=m>>4;let best=null;for(const c of cands)if((c>>4)===s&&c>=m){let gap=false;for(let b=(m&15)+1;b<(c&15);b++)if(sep[s]>>b&1)gap=true;if(!gap)best=c}return best};
  const hRep=repOf(hm);
  if(cands.length===1)return toId(S,cands[0]>>4,cands[0]&15);
  const t0=now(),deadline=t0+budget;
  const exact=!S.unk.length;
  const remain=hand.length;
  const R=cands.map(()=>({ok:0,tk:0,dd:0}));
  let ddN=0,roN=0;
  const known=S.known;
  const solver=createSolver(n,sd.map(x=>x),trump);
  const fill=(deal,H)=>{for(let k=0;k<n;k++){const m=masksOf(known[k]||deal[k],er);H[k][0]=m[0];H[k][1]=m[1];H[k][2]=m[2];H[k][3]=m[3]}};
  const H=[];for(let k=0;k<n;k++)H.push([0,0,0,0]);
  const useDD=exact||remain<=(n===2?13:9);
  // 1) 模擬打完
  const roBudget=useDD?budget*0.25:budget*0.9;
  while(now()-t0<roBudget&&roN<400&&!exact){
    const deal=sampleUnknown(S,true);if(!deal)break;
    fill(deal,H);
    for(let ci=0;ci<cands.length;ci++){
      const m=cands[ci],s=m>>4,b=m&15;
      const HH=H.map(x=>x.slice());HH[me][s]^=1<<b;
      const t2=tr.concat([{p:me,s,b}]);
      let got,ld=leader,trk=t2;
      if(t2.length===n){const w=t2[trickWin(t2,trump)].p;got=sd[w]===0?1:0;ld=w;trk=[]}else got=0;
      got+=rollout(HH,n,sd,trump,S.declPos,ld,trk);
      if(got>=target)R[ci].ok++;R[ci].tk+=got;
    }
    roN++;
  }
  // 2) 雙明手精算
  if(useDD){
    solver.deadline=deadline;
    try{
      while(true){
        const deal=exact?{}:sampleUnknown(S,true);if(!deal)break;
        fill(deal,solver.H);
        const base=tr.slice();
        const res=[];
        for(let ci=0;ci<cands.length;ci++){
          const m=cands[ci],s=m>>4,b=m&15;
          solver.H[me][s]^=1<<b;
          const v=exact?solver.value(leader,base.concat([{s,b}]).map(x=>({s:x.s,b:x.b}))):solver.value(leader,base.concat([{s,b}]).map(x=>({s:x.s,b:x.b})),target-1,target);
          solver.H[me][s]^=1<<b;
          res.push(v);
        }
        for(let ci=0;ci<cands.length;ci++){if(res[ci]>=target)R[ci].dd++;if(exact)R[ci].tk=res[ci]}
        ddN++;
        if(exact||now()>deadline||ddN>=80)break;
      }
    }catch(e){if(e!==TIMEOUT)throw e}
  }
  const useD=exact?ddN>0:ddN>=6;
  let best=-1,bk=null;
  for(let ci=0;ci<cands.length;ci++){
    const r=R[ci];
    const k=useD?[r.dd/ddN,exact?r.tk:(roN?r.ok/roN:0),roN?r.tk/roN:0,cands[ci]===hRep?1:0]:[roN?r.ok/roN:0,roN?r.tk/roN:0,cands[ci]===hRep?1:0,0];
    let better=!bk;
    if(bk)for(let j=0;j<k.length;j++){if(k[j]>bk[j]+1e-9){better=true;break}if(k[j]<bk[j]-1e-9)break}
    if(better){bk=k;best=ci}
  }
  if(!roN&&!ddN)return heur;
  const m=cands[best];
  // 若選到的等值組包含標準打法那張，就出那張
  if(m===hRep)return heur;
  return toId(S,m>>4,m&15);
}

/* ---------- 叫牌 ---------- */
const STRS=['L','C','D','H','S','N'];
const bv=b=>(+b[0]-1)*6+STRS.indexOf(b[1]);
function estTricks(hand,strain){
  const low=strain==='L',trump=SI[strain]!=null?SI[strain]:-1;
  const er=i=>low?12-rnk(i):rnk(i);
  let t=0;
  const tl=trump>=0?hand.filter(i=>suitOf(i)===trump).length:0;
  for(let s=0;s<4;s++){
    const cs=hand.filter(i=>suitOf(i)===s).map(er).sort((a,b)=>b-a),len=cs.length;
    const has=e=>cs.includes(e);
    let q=0;
    if(has(12))q+=1;
    if(has(11))q+=has(12)?1:(len>=2?0.5:0);
    if(has(10)&&len>=3)q+=(has(12)||has(11))?0.5:0.25;
    t+=q;
    if(s===trump)t+=Math.max(0,len-3)*0.9;
    else if(trump<0&&len>=5&&(has(12)||has(11)))t+=len-4;
    else if(trump>=0&&tl>=3){if(len===0)t+=Math.min(1.5,(tl-2)*0.6);else if(len===1)t+=0.6;else if(len===2)t+=0.25}
  }
  if(trump>=0&&tl<=2)t-=1.5;
  return t;
}
function chooseBid(info,estFn){
  const n=info.mode,high=info.high,hv=high?bv(high.b):-1;
  const partner=n===4?(info.me+2)%4:-1;
  const ests={};for(const s of STRS)ests[s]=estFn(s);
  // 隊友目前最高：不要亂蓋
  if(high&&high.p===partner){
    const ps=high.b[1],pl=+high.b[0];
    let bestS=null;for(const s of STRS)if(!bestS||ests[s]>ests[bestS])bestS=s;
    if(ests[bestS]-6<pl+2)return 'P';
  }
  const opts=[];
  for(const s of STRS){
    const maxL=Math.floor(ests[s]+0.2)-6;if(maxL<1)continue;
    let L=1;while(L<=7&&bv(L+s)<=hv)L++;
    if(L<=maxL&&L<=7)opts.push({b:L+s,margin:maxL-L,est:ests[s]});
  }
  if(!opts.length)return 'P';
  opts.sort((a,b)=>b.est-a.est||b.margin-a.margin);
  return opts[0].b;
}
function stdBid(info){
  const hand=info.hand.map(cid),n=info.mode;
  const partner=n===4?(info.me+2)%4:-1;
  const pBids=n===4?info.bids.filter(b=>b.p===partner&&b.b!=='P').map(b=>b.b[1]):[];
  const base=n===4?2.75:n===3?3:3.25;
  return chooseBid(info,s=>{
    let e=estTricks(hand,s)+base;
    if(pBids.length)e+=pBids.includes(s)?1.5:0.75;
    return e;
  });
}
function proBid(info,budget){
  const hand=info.hand.map(cid),n=info.mode;
  // 2 人：換完牌後對方的牌已知 → 每種王牌精算
  if(n===2){
    const used=new Set(hand);for(const e of info.log||[])if(e.c)used.add(cid(e.c));
    const opp=[];for(let i=0;i<52;i++)if(!used.has(i))opp.push(i);
    if(opp.length!==hand.length)return stdBid(info);
    const me=info.me,o=1-me,hands={};hands[me]=hand;hands[o]=opp;
    return chooseBid(info,s=>solveFull(hands,[o,me],h=>h===me?0:1,s,0));
  }
  // 3、4 人：假設別人的牌（叫過的花色較長），我當莊家、左手先出，用標準打法打完，取平均墩數
  const order=n===4?[0,1,2,3]:[info.me,(info.me+1)%3,3,(info.me+2)%3];
  const partner=n===4?(info.me+2)%4:3;
  const myPos=order.indexOf(info.me),lead=(myPos+1)%4;
  const sd=order.map(h=>(h===info.me||h===partner)?0:1),declPos=sd.map(x=>x===0);
  const others=[0,1,2,3].filter(k=>k!==myPos);
  const pool=[];const mine=new Set(hand);for(let i=0;i<52;i++)if(!mine.has(i))pool.push(i);
  const likes={};for(const b of info.bids)if(b.b!=='P'&&SI[b.b[1]]!=null){const k=order.indexOf(b.p);(likes[k]=likes[k]||[]).push(SI[b.b[1]])}
  const sums={};for(const s of STRS)sums[s]=0;
  const t0=now();let k=0;
  while(now()-t0<budget*0.8&&k<120){
    let res=null;
    for(let tries=0;tries<30;tries++){
      const p=pool.slice();for(let i=p.length-1;i>0;i--){const j=(rng()*(i+1))|0;const t=p[i];p[i]=p[j];p[j]=t}
      res={};let off=0;for(const q of others){res[q]=p.slice(off,off+13);off+=13}
      let ok=true;for(const q in likes)if(res[q])for(const s of likes[q])if(res[q].filter(i=>suitOf(i)===s).length<4)ok=false;
      if(ok)break;
    }
    res[myPos]=hand;
    for(const st of STRS){
      const low=st==='L',trump=SI[st]!=null?SI[st]:-1,er=i=>low?12-rnk(i):rnk(i);
      const H=[0,1,2,3].map(q=>masksOf(res[q],er));
      sums[st]+=rollout(H,4,sd,trump,declPos,lead,[]);
    }
    k++;
  }
  if(k<8)return stdBid(info);
  // 調整值由對打測出：4 人照估計叫，3 人積極一點（兩家防守常各自為政）
  const margin=info.bidMargin!=null?+info.bidMargin:(n===3?-1:0);
  return chooseBid(info,s=>sums[s]/k-margin);
}
function solveFull(hands,order,sideOf,strain,leaderPos){
  const low=strain==='L',trump=SI[strain]!=null?SI[strain]:-1;
  const er=i=>low?12-rnk(i):rnk(i);
  const n=order.length,side=order.map(h=>sideOf(h));
  const sv=createSolver(n,side,trump);
  for(let k=0;k<n;k++){const m=[0,0,0,0];for(const i of hands[order[k]])m[suitOf(i)]|=1<<er(i);sv.H[k][0]=m[0];sv.H[k][1]=m[1];sv.H[k][2]=m[2];sv.H[k][3]=m[3]}
  // 用二分＋零窗口求值，比全窗口快
  let lo=0,hi=hands[order[0]].length;
  while(lo<hi){const mid=(lo+hi+1)>>1;if(sv.value(leaderPos,[],mid-1,mid)>=mid)lo=mid;else hi=mid-1}
  return lo;
}

/* ---------- 蜜月換牌 ---------- */
function exchangePlay(info,pro){
  const hand=info.hand.map(cid),trick=info.trick||[],fu=info.faceUp?cid(info.faceUp):null;
  const val=i=>{const r=rnk(i);return r>=8?Math.pow(r-7,1.5):0};
  // 未知牌的平均價值（職業會扣掉看過的牌）
  let E=2.2;
  if(pro){
    const seen=new Set(hand);if(fu!=null)seen.add(fu);for(const e of info.log||[])if(e.c&&e.ph==='exchange')seen.add(cid(e.c));
    // 對方贏走的明牌也算看過
    let r=[],fuCur=null;for(const e of info.log||[]){if(e.fu){fuCur=cid(e.fu)}else if(e.c&&e.ph==='exchange'){r.push(e);if(r.length===2){seen.add(fuCur);r=[]}}}
    let s=0,c=0;for(let i=0;i<52;i++)if(!seen.has(i)){s+=val(i);c++}
    E=c?s/c:2.2;
  }
  const want=fu!=null?val(fu)-E:-9;
  const lowestV=arr=>arr.slice().sort((a,b)=>val(a)-val(b)||rnk(a)-rnk(b))[0];
  const played=new Set();for(const e of info.log||[])if(e.c&&e.ph==='exchange')played.add(cid(e.c));
  const top=i=>{const s=suitOf(i);for(let r=rnk(i)+1;r<13;r++){const j=s*13+r;if(!played.has(j)&&!hand.includes(j))return false}return true};
  if(!trick.length){
    if(want>1){
      const sure=hand.filter(i=>pro?top(i):rnk(i)>=11);
      if(sure.length&&want>0.5)return lowestV(sure);
      if(want>3)return hand.slice().sort((a,b)=>rnk(b)-rnk(a))[0];
    }
    // 丟最沒用的：短門小牌
    const len=s=>hand.filter(i=>suitOf(i)===s).length;
    return hand.slice().sort((a,b)=>val(a)-val(b)||len(suitOf(a))-len(suitOf(b))||rnk(a)-rnk(b))[0];
  }
  const led=cid(trick[0].c),f=hand.filter(i=>suitOf(i)===suitOf(led));
  if(!f.length){const len=s=>hand.filter(i=>suitOf(i)===s).length;return hand.slice().sort((a,b)=>val(a)-val(b)||len(suitOf(a))-len(suitOf(b))||rnk(a)-rnk(b))[0]}
  const win=f.filter(i=>rnk(i)>rnk(led)).sort((a,b)=>rnk(a)-rnk(b));
  const lo=f.slice().sort((a,b)=>rnk(a)-rnk(b))[0];
  if(win.length){
    const w=win[0];
    const gainWin=(fu!=null?val(fu):0)-val(w),gainLose=E-val(lo);
    if(gainWin>gainLose)return w;
  }
  return lo;
}

/* ---------- 入口 ---------- */
function decide(info){
  if(info.seed!=null){let s=info.seed>>>0;rng=()=>{s=(s*1664525+1013904223)>>>0;return s/4294967296}}else rng=Math.random;
  const pro=info.level==='pro';
  if(info.phase==='bidding')return {k:'bid',b:pro?proBid(info,info.budget||1200):stdBid(info)};
  if(info.phase==='exchange')return {k:'play',c:cstr(exchangePlay(info,pro))};
  const card=pro?proPlay(info,info.budget||1200):heurPlay(info);
  return {k:'play',c:cstr(card)};
}
const api={decide,createSolver,solveFull,estTricks,_cid:cid,_cstr:cstr};
if(typeof module!=='undefined'&&module.exports)module.exports=api;
root.QPAI=api;
if(typeof WorkerGlobalScope!=='undefined'&&root instanceof WorkerGlobalScope){
  root.onmessage=e=>{const {id,info}=e.data;let r;try{r=decide(info)}catch(err){r={err:String(err&&err.message||err)}}root.postMessage({id,r})};
}
})(typeof self!=='undefined'?self:globalThis);
