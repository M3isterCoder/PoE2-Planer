/* PoE2 Planer – Tab "Mein Charakter": liest einen Path-of-Building-Export (XML oder Code) und vergleicht ihn mit dem Build.
   Läuft komplett im Browser, es wird nichts hochgeladen. Aufruf: window.PPChar(ctx) aus der HTML. */
window.PPChar=function(C){
const D=C.D,esc=C.esc,EN=C.EN,L=(de,en)=>EN?en:de,$=id=>document.getElementById(id);
const KEY='pp-char',N=D.trees.t10.nodes,IDS=D.trees.t10.ids,RL=D.runeInfo||{};
let ch=null,raw='',src=null,dirH=null,msg='';

// ---------- Einlesen ----------
const ERR={
 empty:()=>L('Da steht noch nichts drin.','There is nothing in there yet.'),
 link:()=>L('Das ist ein Link. Ich brauche den langen Code aus PoB (Import/Export Build → Generate → Copy) oder die gespeicherte Datei.','That is a link. I need the long code from PoB (Import/Export Build → Generate → Copy) or the saved file.'),
 poe1:()=>L('Das ist ein Build aus Path of Exile 1. Du brauchst Path of Building für PoE2.','That is a Path of Exile 1 build. You need Path of Building for PoE2.'),
 bad:()=>L('Damit kann ich nichts anfangen. Nimm die .xml-Datei aus Path of Building oder den kompletten Code, ohne dass vorne oder hinten was fehlt.','I can’t read that. Use the .xml file from Path of Building or the complete code, with nothing missing at the start or end.'),
 noitems:()=>L('In dem Build ist noch kein Charakter drin. Importiere ihn in PoB erst (Passive Tree and Jewels UND Items and Skills), dann speichern.','There is no character in this build yet. Import it in PoB first (Passive Tree and Jewels AND Items and Skills), then save.')};
async function toXml(t){
  t=(t||'').trim();if(!t)throw 'empty';if(t[0]==='<'||t.charCodeAt(0)===0xFEFF)return t.replace(/^\uFEFF/,'');
  if(/^(https?|pob2?):/i.test(t))throw 'link';
  let b=t.replace(/\s+/g,'').replace(/-/g,'+').replace(/_/g,'/').replace(/=+$/,'');while(b.length%4)b+='=';
  try{const bin=Uint8Array.from(atob(b),c=>c.charCodeAt(0));
    return await new Response(new Blob([bin]).stream().pipeThrough(new DecompressionStream('deflate'))).text()}catch(e){throw 'bad'}
}
function modLine(s){
  const tags=(s.match(/^(?:\{[^}]*\})+/)||[''])[0];let t=s.slice(tags.length);const r=/\{range:([\d.]+)\}/.exec(tags),f=r?+r[1]:.5;
  t=t.replace(/\((-?[\d.]+)-(-?[\d.]+)\)/g,(m,a,b)=>{const dec=Math.max((a.split('.')[1]||'').length,(b.split('.')[1]||'').length),v=+a+f*(+b-+a);return String(+v.toFixed(dec))}).replace(/\+-/g,'-');
  return {t,rune:/\{rune\}/.test(tags),ench:/\{enchant\}/.test(tags),frac:/\{fractured\}/.test(tags)}
}
function item(txt){
  const l=txt.split('\n').map(x=>x.trim()).filter(Boolean);const o={rar:'NORMAL',name:'',base:'',q:0,socks:0,runes:[],mods:[],cor:false};
  let i=0;const m=/^Rarity:\s*(\w+)/i.exec(l[0]||'');if(m){o.rar=m[1].toUpperCase();i=1}
  if(/UNIQUE|RARE|RELIC/.test(o.rar)){o.name=l[i++]||'';o.base=l[i++]||''}else{o.name=o.base=l[i++]||''}
  o.name=o.name.replace(/^\{[^}]*\}/,'');o.base=o.base.replace(/^\{[^}]*\}/,'').replace(/^Superior /,'');
  let imp=-1;for(let k=i;k<l.length;k++){const s=l[k];let x;
    if(imp<0){if(x=/^Quality:\s*\+?(\d+)/.exec(s))o.q=+x[1];else if(x=/^Sockets:\s*(.+)/.exec(s)){if(/S/.test(x[1]))o.socks=x[1].split(/\s+/).filter(z=>z==='S').length}
      else if(x=/^Rune:\s*(.+)/.exec(s))o.runes.push(x[1]);else if(x=/^Implicits:\s*(\d+)/.exec(s))imp=+x[1]}
    else if(/^(Corrupted|Twice Corrupted)$/.test(s))o.cor=true;else if(/^(Mirrored|Sanctified|Unidentified|Split)$/.test(s))o[s.toLowerCase()]=true;
    else{const y=modLine(s);y.imp=o.mods.length<imp;o.mods.push(y)}}
  if(/^(Corrupted)$/m.test(txt.replace(/^\s+/gm,'')))o.cor=true;
  return o}
function parse(xml){
  const d=new DOMParser().parseFromString(xml,'text/xml'),r=d.documentElement;
  if(d.querySelector('parsererror'))throw 'bad';if(r.tagName==='PathOfBuilding')throw 'poe1';if(r.tagName!=='PathOfBuilding2')throw 'bad';
  const kid=(p,t)=>p?[...p.children].filter(x=>x.tagName===t):[],one=(p,t)=>kid(p,t)[0],at=(e,a)=>e?e.getAttribute(a)||'':'';
  const b=one(r,'Build'),c={lvl:+at(b,'level')||1,cls:at(b,'className'),asc:at(b,'ascendClassName'),st:{},items:{},skills:[],nodes:[],w1:[],w2:[],jew:[]};
  kid(b,'PlayerStat').forEach(x=>{const v=+at(x,'value');if(isFinite(v))c.st[at(x,'stat')]=v});
  const I=one(r,'Items'),by={};kid(I,'Item').forEach(x=>{by[at(x,'id')]=item([...x.childNodes].filter(n=>n.nodeType===3).map(n=>n.nodeValue).join('\n'))});
  const sets=kid(I,'ItemSet'),set=sets.find(x=>at(x,'id')===at(I,'activeItemSet'))||sets[0]||I;
  kid(set,'Slot').forEach(x=>{const it=by[at(x,'itemId')];if(it)c.items[at(x,'name')]=it});
  const T=one(r,'Tree'),sp=kid(T,'Spec'),S=sp[(+at(T,'activeSpec')||1)-1]||sp[0],nn=e=>at(e,'nodes').split(',').filter(Boolean);
  if(S){c.nodes=nn(S);c.w1=nn(one(S,'WeaponSet1'));c.w2=nn(one(S,'WeaponSet2'));kid(one(S,'Sockets'),'Socket').forEach(x=>{const it=by[at(x,'itemId')];if(it)c.jew.push(it)})}
  const K=one(r,'Skills'),ks=kid(K,'SkillSet'),k=ks.find(x=>at(x,'id')===at(K,'activeSkillSet'))||ks[0]||K;
  kid(k,'Skill').forEach(x=>{const g=kid(x,'Gem').map(y=>({n:at(y,'nameSpec'),sup:/SupportGem|^Support/.test(at(y,'gemId')+' '+at(y,'skillId')),l:+at(y,'level')||0,q:+at(y,'quality')||0,cor:at(y,'corrupted')==='true'})).filter(y=>y.n);if(g.length)c.skills.push({g,src:at(x,'source')})});
  if(!Object.keys(c.items).length&&c.nodes.length<3)throw 'noitems';
  return c}

// ---------- Vergleich ----------
const SL={weapon:'Weapon 1',offhand:'Weapon 2',weapon2:'Weapon 1 Swap',offhand2:'Weapon 2 Swap',helm:'Helmet',body:'Body Armour',gloves:'Gloves',boots:'Boots',amulet:'Amulet',ring1:'Ring 1',ring2:'Ring 2',belt:'Belt',flaskl:'Flask 1',flaskm:'Flask 2',charm1:'Charm 1',charm2:'Charm 2',charm3:'Charm 3'};
const NAME=EN?{weapon:'Weapon',offhand:'Off hand',weapon2:'Weapon (set 2)',offhand2:'Off hand (set 2)',helm:'Helmet',body:'Body armour',gloves:'Gloves',boots:'Boots',amulet:'Amulet',ring1:'Ring 1',ring2:'Ring 2',belt:'Belt',flaskl:'Life flask',flaskm:'Mana flask',charm1:'Charm 1',charm2:'Charm 2',charm3:'Charm 3'}
 :{weapon:'Waffe',offhand:'Zweite Hand',weapon2:'Waffe (Set 2)',offhand2:'Zweite Hand (Set 2)',helm:'Helm',body:'Rüstung',gloves:'Handschuhe',boots:'Stiefel',amulet:'Amulett',ring1:'Ring 1',ring2:'Ring 2',belt:'Gürtel',flaskl:'Life Flask',flaskm:'Mana Flask',charm1:'Charm 1',charm2:'Charm 2',charm3:'Charm 3'};
const isW=s=>/^(weapon|offhand)/.test(s),isArm=s=>/^(helm|body|gloves|boots)$/.test(s);
const nice=l=>C.tr(l).replace(/^\+?#%? (to |of )?/,'').replace(/# to # /,'').replace(/\((hoch|high)\)/,'').trim();
const uniq=g=>g.ex&&!(g.look||[]).length?g.ex[0]:'';
const ELE=/\b(Fire|Cold|Lightning)\b/;
// Ein "Darauf achten"-Text gegen die echten Mods. true / false / null (nicht prüfbar)
function has(look,it){const M=it.mods.filter(m=>!m.rune).map(m=>m.t),any=r=>M.some(x=>r.test(x)),num=(r)=>Math.max(-1,...M.map(x=>{const z=r.exec(x);return z?+z[1]:-1}));
  const l=look;let m;
  if(/Resistance/.test(l)){const n=M.filter(x=>/Resistance/.test(x)&&!/^-/.test(x)).length;return n>=(/^2×/.test(l)?2:1)}
  if(m=/Movement Speed(?: \((\d+))?/.exec(l)){const v=num(/^(\d+)% increased Movement Speed/);return v>=(m[1]?+m[1]:1)}
  if(/maximum Life/.test(l)){m=/\((\d+)\+/.exec(l);return num(/\+(\d+) to maximum Life/)>=(m?+m[1]:1)}
  if(/^\+# to maximum Energy Shield/.test(l))return any(/to maximum Energy Shield/);
  if(/Energy Shield/.test(l))return any(/increased .*Energy Shield/);
  if(/Armour.*Evasion|Evasion.*Armour/.test(l))return any(/increased .*(Armour|Evasion)/);
  if(/also applies/.test(l))return any(/Armour also applies/);
  if(/to Armour/.test(l))return any(/to Armour/);
  if(/Attack Speed/.test(l))return any(/increased Attack Speed/);
  if(/Cast Speed/.test(l))return any(/increased Cast Speed/);
  if(/Critical/.test(l))return any(/Critical/);
  if(/to Level of/.test(l))return any(/to Level of/);
  if(/to Spirit/.test(l))return any(/to Spirit|increased Spirit/);
  if(/Accuracy/.test(l))return any(/Accuracy/);
  if(/Leeched/.test(l))return any(/Leech/);
  if(/Spell Damage/.test(l))return any(/increased .*Spell Damage/);
  if(/Chaos Damage/.test(l))return any(/Chaos Damage/i);
  if(/increased Physical Damage/.test(l))return any(/increased Physical Damage/);
  if(/Attribut/.test(l)&&!/Damage/.test(l))return any(/to all Attributes/);
  if(m=/to (Strength|Dexterity|Intelligence)/.exec(l))return any(new RegExp('to (.*'+m[1]+'|all Attributes)'));
  if(/^Adds/.test(l)){const t=['Physical','Fire','Cold','Lightning'].filter(x=>l.includes(x));if(/Elemental/.test(l))t.push('Fire','Cold','Lightning');return any(new RegExp('^Adds .*('+(t.length?t.join('|'):'\\w+')+') Damage','i'))}
  if(/Damage/.test(l))return any(/Damage/)||(/Attribute/.test(l)&&any(/Strength|Dexterity|Intelligence|Attributes/));
  if(/Recovered/.test(l))return any(/Amount Recovered|Recovery/);if(/Instantly/.test(l))return any(/Instant/);
  if(/Charges per use/.test(l))return any(/Charges per use/);if(/Charges gained/.test(l))return any(/Charges gained/);if(/maximum Charges/.test(l))return any(/maximum Charges|Extra Charges/);if(/Duration/.test(l))return any(/Duration/);
  return null}
const fit=(g,it)=>{if(!it)return 0;const u=uniq(g);if(u)return it.name===u?100:1;const L2=(g.look||[]).map(l=>has(l,it)).filter(x=>x!==null);
  return 5+(it.base&&it.base.includes(g.base)?30:0)+(L2.length?20*L2.filter(Boolean).length/L2.length:0)-(it.rar==='UNIQUE'?4:0)};
function assign(G,it){ // Ringe, Charms, Haupt-/Zweithand und Waffen-Sets dürfen vertauscht sein
  const by=Object.fromEntries(G.map(g=>[g.slot,g])),out={};Object.keys(SL).forEach(s=>out[s]=it[SL[s]]);let sw=false;
  const best=(slots,pool)=>{const P=[];const go=(i,left,acc)=>{if(i===slots.length){P.push(acc);return}left.forEach((x,j)=>go(i+1,left.filter((_,k)=>k!==j),[...acc,x]))};go(0,pool,[]);
    let b=null,bs=-1;P.forEach(p=>{const s=p.reduce((a,x,i)=>a+(by[slots[i]]&&!by[slots[i]].blocked?fit(by[slots[i]],x):0),0);if(s>bs+.01){bs=s;b=p}});return [b,bs]};
  const put=(slots,b)=>slots.forEach((s,i)=>out[s]=b[i]);
  put(['ring1','ring2'],best(['ring1','ring2'],[out.ring1,out.ring2])[0]);put(['charm1','charm2','charm3'],best(['charm1','charm2','charm3'],[out.charm1,out.charm2,out.charm3])[0]);
  const a=[out.weapon,out.offhand],b=[out.weapon2,out.offhand2],A=['weapon','offhand'],Z=['weapon2','offhand2'];
  const n1=best(A,a),n2=best(Z,b),s1=best(A,b),s2=best(Z,a);
  if(by.weapon2&&b.some(Boolean)&&s1[1]+s2[1]>n1[1]+n2[1]+20){sw=true;put(A,s1[0]);put(Z,s2[0])}else{put(A,n1[0]);if(b.some(Boolean))put(Z,n2[0])}
  return [out,sw]}
const alloc=c=>{const s=new Set();[...Object.values(c.items),...c.jew].forEach(i=>i.mods.forEach(m=>{const x=/^Allocates (.+)$/.exec(m.t);if(x)s.add(x[1].replace(/ \(.*\)$/,''))}));return s};
const ROM={I:1,II:2,III:3,IV:4,V:5},spl=n=>{const m=/^(.*) (I{1,3}|IV|V)$/.exec(n);return m?[m[1],ROM[m[2]]]:[n,1]},tier=(a,b)=>{const x=spl(a),y=spl(b);return x[0]===y[0]&&x[1]>=y[1]};
const CAP=[2,3,3,4,4,4,5,5];
const stFor=(B,l)=>{const u=B.phases.findIndex(p=>{const m=/(\d+)\D+(\d+)/.exec(p.lv);return m&&l<=+m[2]});return u<0?B.phases.length-1:u};
const list=a=>a.length<2?a.join(''):a.slice(0,-1).join(', ')+L(' und ',' and ')+a[a.length-1];
function analyse(B,st,c){
  const P=B.phases[st],end=st>=6,R={gear:[],skills:[],tree:{},asc:{},val:[],todo:[]},todo=(p,t,h,x)=>R.todo.push(Object.assign({p,t,h},x||{}));
  const ba=B.cls.split(' · ').slice(-1)[0],bc=B.cls.split(' · ')[0];
  R.classOk=c.asc&&c.asc!=='None'?c.asc===ba:c.cls===bc;R.want=ba;
  const have=new Set(c.nodes),al0=alloc(c),hasN=n=>al0.has(n)||c.nodes.some(id=>{const i=ix[id];return i!==undefined&&N[i][3]===n});
  const ci=hasN('Chaos Inoculation')||c.st.Life===1;R.ci=ci;
  // Ausrüstung
  const capped=['FireResist','ColdResist','LightningResist'].every(k=>c.st[k]>=75),spare=capped?Math.min(...['Fire','Cold','Lightning'].map(k=>c.st[k+'ResistOverCap']||0)):0,rings=[c.items['Ring 1'],c.items['Ring 2']].filter(Boolean);let deadL=[];
  const G=P.gear.filter(g=>!g.blocked),[mine,sw]=assign(P.gear,c.items);R.sw=sw;
  for(const g of G){const it=mine[g.slot],u=uniq(g),nm=NAME[g.slot]||g.label,r={g,it,nm,s:2,n:[]};R.gear.push(r);const tr=g.src&&g.src.trade?{url:g.src.trade}:{};const minor=/^(flask|charm)/.test(g.slot);
    if(!it){r.s=0;r.n.push([0,L('Da steckt nichts drin.','Nothing equipped here.')]);todo(minor?35:85,L(`${nm} ist leer`,`${nm} is empty`),L(`Der Plan nimmt hier ${u||g.base}.`,`The plan uses ${u||g.base} here.`),Object.assign({go:g.slot},tr));continue}
    if(u){if(it.name===u)r.n.push([2,L('Genau das Unique aus dem Plan.','Exactly the unique from the plan.')]);
      else{r.s=minor?1:0;r.n.push([r.s,L(`Der Plan nimmt ${u}.`,`The plan uses ${u}.`)]);todo(minor?22:isW(g.slot)?70:58,L(`${u} besorgen (${nm})`,`Get ${u} (${nm})`),L(`Du trägst da gerade ${it.name}. Wenn es noch zu teuer ist, spar drauf.`,`You currently wear ${it.name} there. If it is still too expensive, save up for it.`),Object.assign({go:g.slot},tr))}}
    else{const lk=(g.look||[]).map(l=>[l,has(l,it)||(/Leech/.test(l)&&rings.some(x=>has(l,x)))||(capped&&/Resistance/.test(l))]).filter(x=>x[1]!==null&&!(ci&&/maximum Life/.test(x[0]))),miss=lk.filter(x=>!x[1]).map(x=>x[0]);
      if(it.rar==='UNIQUE'){r.s=1;r.n.push([1,L(`Du trägst ein Unique, der Plan nimmt hier ein Rare (${g.base}).`,`You wear a unique, the plan uses a rare here (${g.base}).`)])}
      if(lk.length&&!miss.length)r.n.push([2,L('Alles drauf, worauf es ankommt.','Has everything that matters.')]);
      else if(miss.length&&it.rar!=='UNIQUE'){const half=miss.length>lk.length/2;if(half)r.s=Math.min(r.s,minor?1:0);else r.s=Math.min(r.s,1);r.n.push([half&&!minor?0:1,L('Fehlt: ','Missing: ')+miss.map(nice).join(' · ')]);
        if(!minor)todo(half?isW(g.slot)?62:50:30,L(`${nm} verbessern`,`Upgrade: ${nm}`),L('Es fehlt: ','Missing: ')+miss.map(nice).join(', ')+'.',Object.assign({go:g.slot},tr))}
      if(!it.base.includes(g.base)&&isW(g.slot)){r.n.push([1,L(`Andere Waffe: Der Plan nimmt ${g.base}.`,`Different weapon: the plan uses ${g.base}.`)]);r.s=Math.min(r.s,1)}}
    if(ci&&!minor&&it.rar!=='UNIQUE'){const d=it.mods.filter(m=>!m.rune).map(m=>/^\+(\d+) to maximum Life$/.exec(m.t)).find(Boolean);if(d){deadL.push([nm,+d[1],g.slot]);r.s=Math.min(r.s,1);r.n.push([1,L(`+${d[1]} Life bringt dir nichts: Mit Chaos Inoculation hast du immer 1 Life. Hier gehört Energy Shield hin.`,`+${d[1]} life does nothing: with Chaos Inoculation you always have 1 life. This should be Energy Shield.`)])}}
    // Qualität
    const swap=r.s===0;if(!swap&&end&&(isArm(g.slot)||isW(g.slot))&&!(g.q&&g.q.no)&&g.q&&!/Quiver/.test(it.base)&&it.q<20){
      if(it.cor)r.n.push([3,L(`Qualität ${it.q} %, geht nicht mehr höher, weil es corrupted ist.`,`Quality ${it.q}%, can’t go higher because it is corrupted.`)]);
      else{r.s=Math.min(r.s,1);r.n.push([1,L(`Qualität erst ${it.q} %. Mit ${g.q.cur} auf 20 % bringen.`,`Quality is only ${it.q}%. Bring it to 20% with ${g.q.cur}.`)]);R.qual=(R.qual||[]).concat([[nm,g.q.cur]])}}
    // Runen
    const pr=(g.runes||[]).map(x=>x[0]).filter(Boolean),ri=n=>RL[n]||{};
    if(pr.length||it.runes.length||it.socks){const rs=it.runes.filter(x=>x!=='None'),free=it.socks-rs.length;const uq=it.rar==='UNIQUE',frA=it.mods.filter(m=>m.frac&&!m.rune&&/^Adds .*(Fire|Cold|Lightning) Damage/i.test(m.t)),free0=it.mods.some(m=>!m.frac&&!m.rune&&/^Adds .*(Fire|Cold|Lightning|Chaos) Damage/i.test(m.t)),fr=free0?[]:frA; // fractured bleibt, der Rest wird umgewandelt
      const can=n=>!(it.cor&&ri(n).c)&&!(uq&&ri(n).u)&&!(n==='Betrayal of Aldur'&&fr.length);const good=pr.filter(can);
      if(free>0){r.s=Math.min(r.s,1);r.n.push([1,L(`${free===1?'Ein Rune-Platz ist':free+' Rune-Plätze sind'} leer.`,`${free} rune socket${free>1?'s are':' is'} empty.`)]);todo(66,L(`Leerer Rune-Platz: ${nm}`,`Empty rune socket: ${nm}`),good.length?L(`Der Plan nimmt ${list(good)}.`,`The plan uses ${list(good)}.`):L('Nimm eine, die dir gerade fehlt, zum Beispiel für Resis.','Take one you need right now, for example for resistances.'),{go:g.slot})}
      else if(!swap&&!it.socks&&pr.length&&!it.cor&&(isW(g.slot)||isArm(g.slot))){r.s=Math.min(r.s,1);r.n.push([1,L("Kein Rune-Platz. Den macht dir ein Artificer's Orb.","No rune socket. An Artificer's Orb adds one.")]);todo(48,L(`Kein Rune-Platz: ${nm}`,`No rune socket: ${nm}`),L("Mit einem Artificer's Orb, dann die Rune rein"+(good.length?` (${list(good)}).`:'.'),"Use an Artificer's Orb, then add the rune"+(good.length?` (${list(good)}).`:'.')),{go:g.slot})}
      if(rs.length){const same=rs.filter(x=>pr.includes(x));if(same.length||!pr.length)r.n.push([same.length?2:3,L('Rune: ','Rune: ')+list(rs)+'.']);
        else{const no=pr.filter(n=>!can(n));r.n.push([3,L(`Rune: ${list(rs)}. Im Plan: ${list(pr)}.`,`Rune: ${list(rs)}. In the plan: ${list(pr)}.`)+(no.length?' '+(no.includes('Betrayal of Aldur')&&fr.length?L('Betrayal of Aldur passt auf dein Teil aber nicht: Der Elementar-Schaden ist fractured, den kann die Rune nicht umwandeln.','But Betrayal of Aldur does not fit your item: its elemental damage is fractured, the rune can’t convert it.'):L(`${list(no)} geht bei deinem Teil nicht, weil es ${it.cor?'corrupted':'ein Unique'} ist.`,`${list(no)} does not work on your item because it is ${it.cor?'corrupted':'a unique'}.`)):'')])}}
      if(rs.includes('Betrayal of Aldur')&&frA.length&&free0)r.n.push([3,L('Der fractured Mod bleibt, wie er ist. Den restlichen Elementar-Schaden macht Betrayal of Aldur zu Chaos.','The fractured mod stays as it is. Betrayal of Aldur turns the rest of the elemental damage into chaos.')]);
      if(rs.includes('Betrayal of Aldur')&&fr.length){r.s=0;r.n.push([0,L('Betrayal of Aldur wandelt fractured Mods nicht um.','Betrayal of Aldur does not convert fractured mods.')]);todo(72,L(`Falsche Rune in ${nm}`,`Wrong rune in: ${nm}`),L('Dein Elementar-Schaden ist fractured. Den kann Betrayal of Aldur nicht zu Chaos machen.','Your elemental damage is fractured. Betrayal of Aldur can’t turn it into chaos.'),{go:g.slot})}}
  }
  if(deadL.length)todo(74,L('Life gegen Energy Shield tauschen','Swap life for Energy Shield'),L(`Auf ${list(deadL.map(x=>x[0]))} steckt Life, das mit Chaos Inoculation komplett verpufft. Such dir da nach und nach Teile mit „+ to maximum Energy Shield“.`,`${list(deadL.map(x=>x[0]))}: life is wasted here because of Chaos Inoculation. Bit by bit, look for items with “+ to maximum Energy Shield” instead.`)+(spare>=10?L(` Deine Resis sind mindestens ${spare} % über dem Cap, da ist also Luft.`,` Your resistances are at least ${spare}% over the cap, so there is room.`):''),{go:deadL[0][2]});
  if(R.qual)todo(44,L('Qualität auf 20 % bringen','Bring quality to 20%'),R.qual.map(x=>x[0]+' ('+x[1]+')').join(', ')+'.',{go:'body'});
  // "Limited to: 1"-Runen doppelt (pro Waffen-Set gezählt)
  const dup=new Map();for(const set of [['Weapon 1','Weapon 2'],['Weapon 1 Swap','Weapon 2 Swap']]){const cnt={};for(const [s,it] of Object.entries(c.items)){if(/^Weapon/.test(s)&&!set.includes(s))continue;it.runes.forEach(n=>{const l=(RL[n]||{}).l;if(!l)return;const k=l===1?n:l;(cnt[k]=cnt[k]||[]).push([n,it])})}
    Object.values(cnt).forEach(a=>{if(a.length>1){const n=[...new Set(a.map(x=>x[0]))].join(' + ');dup.set(n,a.map(x=>x[1]))}})}
  dup.forEach((its,n)=>{const rs=R.gear.filter(r=>its.includes(r.it));rs.forEach(r=>{if(r.s)r.lb=L('Rune tauschen','swap rune');r.s=0;r.n.unshift([0,L(`${n} steckt doppelt drin, erlaubt ist nur eine.`,`${n} is socketed twice, only one is allowed.`)])});
    todo(98,L(`${n} steckt doppelt drin`,`${n} is socketed twice`),L(`In ${list([...new Set(its)].map(x=>x.name))}. Davon darfst du nur eine tragen („Limited to: 1“), sonst sperrt das Spiel dir ein Item. Steck in eins der Teile eine andere Rune.`,`In ${list([...new Set(its)].map(x=>x.name))}. You may only wear one of these (“Limited to: 1”), otherwise the game disables an item. Put a different rune into one of them.`),{go:(rs[0]||{g:{slot:'weapon'}}).g.slot})});
  // Skills
  const ps=B.skills.filter(g=>g.from<=st&&(g.to===undefined||st<=g.to)&&!g.alt),used=new Set();
  ps.forEach((g,gi)=>{const m=g.gems[0],sup=g.gems.slice(1).filter(x=>x.s<=st).slice(0,CAP[st]).map(x=>x.n);let b=null,bs=-1;
    c.skills.forEach((s,i)=>{const h=s.g.find(x=>x.n===m.n);if(!h)return;const v=s.g.filter(x=>sup.includes(x.n)).length+(used.has(i)?-5:0);if(v>bs||!b){bs=v;b=[s,h,i]}});
    const main=/^(Hauptskill|Main skill)/.test(g.role)||gi===0,r={g,m,s:2,n:[],role:g.role};R.skills.push(r);
    if(!b){r.s=main?0:1;const vi=/^(?:Von|From) ([^·]+)/.exec(g.role),vn=vi&&vi[1].trim(),wn=vn&&Object.values(c.items).some(x=>x.name===vn);if(wn){r.s=3;r.h=1}r.n.push([r.s,wn?L(`Kommt von deinem ${vn}. PoB hat keine Supports dafür mitgeschickt. Im Plan: ${list(sup)}.`,`Comes from your ${vn}. PoB sent no supports for it. In the plan: ${list(sup)}.`):vi?L(`Kommt von ${vn}, das hast du noch nicht.`,`Comes from ${vn}, you don’t have it yet.`):L('Hast du nicht drin.','You don’t have it.')]);if(!vi)todo(main?80:40,L(`${m.n} fehlt`,`${m.n} is missing`),(sup.length?L('Mit diesen Supports: ','With these supports: ')+list(sup)+'.':L('Reinstecken, fertig.','Just socket it.')),{sk:1});return}
    used.add(b[2]);r.h=b[1];const all=b[0].g.filter(x=>x!==b[1]).map(x=>x.n),my=b[0].g.filter(x=>x.sup).map(x=>x.n),ms=sup.filter(x=>!all.some(y=>tier(y,x))),ex=my.filter(x=>!sup.some(y=>tier(x,y)));
    if(!ms.length)r.n.push([2,sup.length?L('Alle Supports passen.','All supports match.'):L('Passt.','Fine.')]);
    else{r.s=ms.length>=Math.max(2,sup.length*.6)?(main?0:1):1;r.n.push([r.s,L('Fehlt: ','Missing: ')+ms.join(' · ')+(ex.length?L('. Dafür raus: ','. Remove for that: ')+ex.slice(0,ms.length).join(' · '):'')]);
      todo(main?60:26-gi/10,L(`Supports bei ${m.n} tauschen`,`Change supports on ${m.n}`),L('Rein: ','Add: ')+ms.join(', ')+(ex.length?L('. Raus: ','. Remove: ')+ex.slice(0,ms.length).join(', '):'')+'.',{sk:1})}
    if(st===7&&m.lvl&&b[1].l&&b[1].l<m.lvl-1&&!/^(Tree|Item):/.test(b[0].src)){r.s=Math.min(r.s,1);r.n.push([1,L(`Gem-Level ${b[1].l}, im Plan ${m.lvl}.`,`Gem level ${b[1].l}, plan has ${m.lvl}.`)]);if(main)todo(46,L(`${m.n} höher leveln`,`Level up ${m.n}`),L(`Von ${b[1].l} auf ${m.lvl}.`,`From ${b[1].l} to ${m.lvl}.`),{sk:1})}
    if(end&&b[1].q<20&&!b[1].cor&&!/^(Tree|Item):/.test(b[0].src)){r.n.push([main?1:3,L(`Qualität ${b[1].q} %. Mit Gemcutter's Prism auf 20 %.`,`Quality ${b[1].q}%. Use Gemcutter's Prism up to 20%.`)]);if(main){r.s=Math.min(r.s,1);todo(42,L(`${m.n} auf 20 % Qualität`,`${m.n} to 20% quality`),L("Mit Gemcutter's Prism, jedes gibt 5 %.","With Gemcutter's Prism, each adds 5%."),{sk:1})}}
  });
  const pn=new Set(ps.map(g=>g.gems[0].n));R.xs=[...new Set(c.skills.filter((s,i)=>!used.has(i)).map(s=>s.g.find(x=>!x.sup)).filter(Boolean).map(x=>x.n))].filter(n=>!pn.has(n)&&!/^(Bow Shot|Dagger Stab|Sword Slash|Quarterstaff Strike|Crossbow Shot|Maul|Shred|Parry|Raise Shield|Punch|Spear Stab|Mace Strike|Axe Slash)$/.test(n));
  // Skilltree
  const BT=B.treeSt?(B.treeSt.find(t=>st<=t.to)||B.treeSt[B.treeSt.length-1]):B.tree,alRaw=Object.entries(BT.alloc).filter(([k,s])=>s<=st).map(x=>+x[0]),ws=BT.ws||{},useSets=c.w1.length+c.w2.length>0; // Ohne Waffen-Set-Punkte zählt nur die einfache Ansicht, wie im Skilltree
  const al=alRaw.filter(i=>useSets||!((ws[i]&&ws[i]!==(BT.simple||1))||(BT.hs||[]).includes(i)));
  const wt=al.filter(i=>N[i][2]!==5),ok=wt.filter(i=>have.has(IDS[i])).length;
  const big=al.filter(i=>N[i][2]===1||N[i][2]===2),info=Object.fromEntries(BT.notables.map(k=>[k[0],k]));
  const miss=big.filter(i=>!have.has(IDS[i])&&!al0.has(N[i][3])),bs=new Set(alRaw.map(i=>N[i][3]));
  const myI=c.nodes.map(id=>ix[id]).filter(i=>i!==undefined),extra=myI.filter(i=>(N[i][2]===1||N[i][2]===2)&&!bs.has(N[i][3]));
  const pts=myI.filter(i=>N[i][2]!==5).length;R.tree={ok,all:wt.length,big:big.length,miss:miss.map(i=>[i,info[i]]),extra,pts,has:c.nodes.length>2,simple:!useSets&&Object.keys(ws).length>0};
  if(c.nodes.length>2){const key=miss.filter(i=>N[i][2]===2);key.forEach(i=>todo(56,L(`Keystone ${N[i][3]} fehlt`,`Keystone ${N[i][3]} is missing`),info[i]&&info[i][6]?C.tr(info[i][6]):N[i][4].split('\n')[0],{tr:i}));
    const o=miss.filter(i=>N[i][2]!==2);if(o.length)todo(big.length-miss.length<big.length/2?54:34,L(`${o.length} große Punkte im Skilltree fehlen`,`${o.length} notables missing in the skill tree`),list(o.slice(0,4).map(i=>N[i][3]))+(o.length>4?L(' und mehr, siehe unten',' and more, see below'):'')+'.'+(extra.length?L(' Punkte dafür kannst du dir hier holen: ',' You can take the points from: ')+list(extra.slice(0,3).map(i=>N[i][3]))+'.':''),{tr:o[0]})}
  else todo(88,L('Skilltree fehlt im Import','Skill tree missing in the import'),L('Klick in PoB auch auf „Passive Tree and Jewels“ und speicher nochmal.','Also click “Passive Tree and Jewels” in PoB and save again.'));
  // Ascendancy
  const A=B.asc,aa=A.alloc.filter(x=>x[1]>=0&&x[1]<=st&&!(x[2]!=null&&st>x[2])&&A.nodes[x[0]][2]===1).map(x=>x[0]);
  R.asc={all:aa,ok:aa.filter(i=>have.has((A.ids||[])[i]))};
  if(R.classOk&&c.nodes.length>2){const m=aa.filter(i=>!R.asc.ok.includes(i));const spent=(A.ids||[]).filter((id,i)=>A.nodes[i][2]!==5&&have.has(id)).length;R.asc.spent=spent;
    if(m.length)todo(64,L(`Ascendancy: ${list(m.map(i=>A.nodes[i][3]))} fehlt`,`Ascendancy: ${list(m.map(i=>A.nodes[i][3]))} missing`),spent>=2*Math.ceil(aa.length)?L('Du hast die Punkte schon, sie sitzen nur woanders. Umskillen geht beim Hooded One.','You already have the points, they are just elsewhere. You can respec at the Hooded One.'):L('Dafür brauchst du die nächste Trial.','You need the next trial for that.'),{as:1})}
  // Werte
  const S=c.st,v=(n,val,s,h)=>R.val.push([n,val,s,h||'']),f=x=>Math.round(x).toLocaleString(EN?'en-US':'de-DE');
  if('FireResist' in S){const cap=st>=5?75:st>=3?60:30,low=[];[['FireResist',L('Feuer-Resi','Fire res')],['ColdResist',L('Kälte-Resi','Cold res')],['LightningResist',L('Blitz-Resi','Lightning res')]].forEach(([k,n])=>{const x=Math.round(S[k]);const s=x>=cap?2:x>=cap-15?1:0;v(n,x+' %',s,s<2?L(`Ziel ${cap} %, es fehlen ${cap-x}.`,`Goal ${cap}%, ${cap-x} short.`):S[k+'OverCap']>0?L(`${Math.round(S[k+'OverCap'])} % über dem Cap`,`${Math.round(S[k+'OverCap'])}% over the cap`):'');if(s<2)low.push([n,cap-x,s])});
    if(low.length)todo(low.some(x=>!x[2])?92:78,L('Resis hochziehen','Raise your resistances'),low.map(x=>L(`${x[0]}: noch ${x[1]} %`,`${x[0]}: ${x[1]}% to go`)).join(', ')+L('. Das bringt dir am meisten Überleben, zum Beispiel über Ringe, Runen oder Stiefel.','. This helps your survival the most, for example with rings, runes or boots.'));
    if(ci)v(L('Chaos-Resi','Chaos res'),L('immun','immune'),2,'Chaos Inoculation');else v(L('Chaos-Resi','Chaos res'),Math.round(S.ChaosResist||0)+' %',end&&S.ChaosResist<0?1:3,end&&S.ChaosResist<0?L('Unter 0 ist gefährlich.','Below 0 is dangerous.'):'')}
  if(!ci&&S.Life)v('Life',f(S.Life),3);if(S.EnergyShield>0){const g=(P.stats.find(x=>x[0]==='Energy Shield')||[])[1],t=g?+g.replace(/[^\d]/g,''):0;const s=!t?3:S.EnergyShield>=t*.95?2:S.EnergyShield>=t*.7?1:0;v('Energy Shield',f(S.EnergyShield),s,t?L(`Ziel im Plan: ${g}`,`Plan goal: ${g.replace('.',',')}`):'');if(t&&s<2&&end)todo(s?40:68,L('Mehr Energy Shield','More Energy Shield'),L(`Du hast ${f(S.EnergyShield)}, der Plan will ${g}. Qualität und Runen auf der Rüstung helfen am schnellsten.`,`You have ${f(S.EnergyShield)}, the plan wants ${g.replace('.',',')}. Quality and runes on your armour help the fastest.`),{go:'body'})}
  if(S.TotalEHP){const pe=st===7&&B.power&&B.power.ehp;v(L('Aushalten (EHP)','Toughness (EHP)'),f(S.TotalEHP),pe?(S.TotalEHP>=pe*.6?2:S.TotalEHP>=pe*.3?3:1):3,pe?L(`Top-Spieler: ${f(pe)}`,`Top players: ${f(pe)}`):'')}
  if(S.Spirit){const n=B.spirit&&B.spirit[st]?B.spirit[st][0]:0;v('Spirit',f(S.Spirit),n?S.Spirit>=n?2:1:3,n?L(`Der Plan belegt ${n}.`,`The plan uses ${n}.`):'')}
  R.todo.sort((a,b)=>b.p-a.p);
  const pct=a=>a.length?Math.round(100*a.reduce((x,y)=>x+y.s/2,0)/a.length):null,gw=R.gear.filter(r=>!/^(flask|charm)/.test(r.g.slot));
  R.pct={gear:pct(gw),skills:pct(R.skills),tree:R.tree.has?Math.round(100*(R.tree.big?(big.length-miss.length)/big.length:1)):null,asc:aa.length?Math.round(100*R.asc.ok.length/aa.length):null};
  const all=[[R.pct.gear,4],[R.pct.skills,3],[R.pct.tree,2],[R.pct.asc,1]].filter(x=>x[0]!=null);R.pct.all=all.length?Math.round(all.reduce((a,x)=>a+x[0]*x[1],0)/all.reduce((a,x)=>a+x[1],0)):0;
  return R}
const ix={};IDS.forEach((id,i)=>ix[id]=i);

// ---------- Speicher + automatisch neu laden ----------
const keep=()=>{try{localStorage.setItem(KEY,JSON.stringify({raw,src}))}catch(e){}};
const idb=(mode,fn)=>new Promise((ok,no)=>{let q;try{q=indexedDB.open('pp-char',1)}catch(e){return no(e)}q.onupgradeneeded=()=>q.result.createObjectStore('h');q.onerror=()=>no(q.error);q.onsuccess=()=>{const t=q.result.transaction('h',mode);let r;try{r=fn(t.objectStore('h'))}catch(e){q.result.close();return no(e)}t.oncomplete=()=>{ok(r.result);q.result.close()};t.onerror=()=>{no(t.error);q.result.close()}}});
const sig=c=>{const o={};Object.entries(c.items).forEach(([k,i])=>o['i'+k]=i.name+'|'+i.q+'|'+i.runes.join()+'|'+i.mods.map(m=>m.t).join());return o};
function changes(a,b){if(!a)return null;const o=[],x=sig(a),y=sig(b),nm=Object.fromEntries(Object.entries(SL).map(([k,v])=>['i'+v,NAME[k]]));
  if(a.lvl!==b.lvl)o.push(`Level ${a.lvl} → ${b.lvl}`);for(const k of new Set([...Object.keys(x),...Object.keys(y)]))if(x[k]!==y[k]&&nm[k])o.push(nm[k]);
  const g=c=>c.skills.map(z=>z.g.map(q=>q.n+q.l+'/'+q.q).join()).sort().join(';');if(g(a)!==g(b))o.push('Skills');
  const n=b.nodes.filter(z=>!a.nodes.includes(z)).length,m=a.nodes.filter(z=>!b.nodes.includes(z)).length;if(n||m)o.push(L('Skilltree','Skill tree')+` (+${n}/−${m})`);return o}
async function load(text,name,quiet,mod){try{const x=await toXml(text),c=parse(x),d=ch&&src&&src.name===(name||'')?changes(ch,c):null;ch=c;raw=x;src={name:name||'',at:Date.now(),mod:mod||0,diff:d};msg='';keep();if(quiet)render();else C.setStage(stFor(C.B(),c.lvl));return true}catch(e){if(!quiet){msg=(ERR[e]||ERR.bad)();render()}return false}}
async function newest(h,depth){let L0=[];const go=async(d,n)=>{for await(const e of d.values()){if(e.kind==='file'&&/\.xml$/i.test(e.name)&&!/^(Settings|manifest)\.xml$/i.test(e.name))L0.push(await e.getFile());else if(e.kind==='directory'&&n>0)await go(e,n-1)}};await go(h,depth);
  L0.sort((a,b)=>b.lastModified-a.lastModified);for(const f of L0.slice(0,8))if((await f.text()).includes('<PathOfBuilding2'))return f;return null}
let lost=false,seen='';
async function pull(ask){if(!dirH)return false;try{let p=await dirH.queryPermission({mode:'read'});if(p!=='granted'&&ask)p=await dirH.requestPermission({mode:'read'});if(p!=='granted'){if(!lost){lost=true;render()}return false}
    const was=lost;lost=false;const f=dirH.kind==='file'?await dirH.getFile():await newest(dirH,2);if(!f){if(ask){msg=L('In dem Ordner liegt noch kein gespeicherter Build. Speicher in PoB erst mit Strg+S.','There is no saved build in that folder yet. Save in PoB first with Ctrl+S.');render()}return false}
    const id=f.name+f.lastModified,nm=f.name.replace(/\.xml$/i,''),same=src&&src.name===nm&&src.mod===f.lastModified;if(!ask&&(id===seen||same)){if(was)render();return false}seen=id;
    if(ask&&same){src.at=Date.now();src.diff=[];keep();render();return true}
    return await load(await f.text(),nm,!ask,f.lastModified)}catch(e){if(ask){msg=L('Die Datei lässt sich gerade nicht lesen. Verbinde sie nochmal neu.','The file can’t be read right now. Connect it again.');render()}return false}}
async function link(h){dirH=h;seen='';lost=false;src=null;try{await idb('readwrite',s=>s.put(h,'dir'))}catch(e){}await pull(true)}
async function unlink(){dirH=null;lost=false;try{await idb('readwrite',s=>s.delete('dir'))}catch(e){}}
async function connect(){try{await link(await showDirectoryPicker({id:'pob',mode:'read',startIn:'documents'}))}catch(e){if(e&&e.name!=='AbortError'){msg=L('Der Browser lässt das hier nicht zu. Nimm einfach „Datei auswählen“.','The browser does not allow this here. Just use “Choose file”.');render()}}}
async function chooseFile(){if(!window.showOpenFilePicker)return $('mc-file').click();try{const [h]=await showOpenFilePicker({id:'pob',startIn:'documents',types:[{description:'Path of Building',accept:{'text/xml':['.xml'],'text/plain':['.txt']}}]});await link(h)}catch(e){if(e&&e.name!=='AbortError')$('mc-file').click()}}
const tick=()=>{if(dirH&&C.view()==='me'&&!document.hidden)pull(false)};addEventListener('focus',tick);document.addEventListener('visibilitychange',tick);setInterval(tick,3000);
try{const s=JSON.parse(localStorage.getItem(KEY)||'null');if(s&&s.raw){raw=s.raw;src=s.src;ch=parse(raw)}}catch(e){ch=null}
if(window.showDirectoryPicker)idb('readonly',s=>s.get('dir')).then(h=>{if(h){dirH=h;if(C.view()==='me'){render();tick()}}}).catch(()=>{});

// ---------- Anzeige ----------
const LV=EN?['swap','almost','fits','']:['tauschen','fast','passt',''];
const notes=n=>`<ul class="mcn">${n.map(x=>`<li class="s${x[0]}">${esc(x[1])}</li>`).join('')}</ul>`;
const when=t=>{const d=new Date(t);return d.toLocaleDateString(EN?'en-GB':'de-DE',{day:'2-digit',month:'2-digit'})+', '+d.toLocaleTimeString(EN?'en-GB':'de-DE',{hour:'2-digit',minute:'2-digit'})};
const dirOk=()=>!!window.showDirectoryPicker;
function inputHTML(){return `<div class="mcin">
  <div class="mcbtns">${dirOk()?`<button class="mcb main" data-a="dir">${L('PoB-Ordner verbinden','Connect PoB folder')}</button>`:''}<button class="mcb${dirOk()?'':' main'}" data-a="file">${L('Datei auswählen','Choose file')}</button><button class="mcb" data-a="code">${L('Code einfügen','Paste code')}</button></div>
  <p class="mute">${dirOk()?L('Mach das nur einmal. Speicherst du danach in PoB, aktualisiert sich die Seite von selbst. Beim Ordner nimmt der Planer immer den Build, den du zuletzt gespeichert hast. Eine Datei kannst du auch einfach hier reinziehen.','You only do this once. When you save in PoB afterwards, the page updates by itself. With the folder, the planner always takes the build you saved last. You can also just drop a file here.'):L('Du kannst die Datei auch einfach hier reinziehen.','You can also just drop the file here.')}</p>
  <div id="mc-code" hidden><textarea id="mc-ta" rows="3" spellcheck="false" aria-label="PoB Code" placeholder="${L('Langen Code aus PoB hier rein','Paste the long PoB code here')}"></textarea><button class="mcb main" data-a="read">${L('Auswerten','Analyse')}</button></div>
  <input type="file" id="mc-file" accept=".xml,.txt" hidden>${msg?`<p class="mcerr" role="alert">${esc(msg)}</p>`:''}</div>`}
const steps=()=>`<ol class="mcst">
  <li><b>${L('Path of Building (PoE2) öffnen','Open Path of Building (PoE2)')}</b><span>${L('Neuen Build anlegen, dann oben links auf „Import/Export Build“.','Create a new build, then click “Import/Export Build” at the top left.')}</span></li>
  <li><b>${L('Einmal anmelden','Log in once')}</b><span>${L('Auf „Authorize with Path of Exile“ klicken. Das geht über die offizielle Seite, PoB sieht dein Passwort nicht.','Click “Authorize with Path of Exile”. This runs through the official site, PoB never sees your password.')}</span></li>
  <li><b>${L('Charakter holen','Get your character')}</b><span>${L('Charakter auswählen, dann nacheinander auf „Passive Tree and Jewels“ und „Items and Skills“.','Pick your character, then click “Passive Tree and Jewels” and “Items and Skills”.')}</span></li>
  <li><b>${L('Speichern mit Strg+S','Save with Ctrl+S')}</b><span>${L('Liegt dann normalerweise in Dokumente → Path of Building (PoE2) → Builds.','It usually ends up in Documents → Path of Building (PoE2) → Builds.')}</span></li></ol>`;
const statusHTML=()=>lost?`<p class="mcnote s1">${L('Der Browser will nochmal dein Okay, bevor ich in die PoB-Datei schauen darf. Klick auf „Neu laden“.','The browser wants your okay again before I may read the PoB file. Click “Reload”.')}</p>`:!src||!src.diff?'':src.diff.length?`<p class="mcnote s2">${L('Neu eingelesen. Geändert: ','Reloaded. Changed: ')}${esc(src.diff.join(', '))}</p>`:`<p class="mcnote s1">${L('Nichts Neues in der Datei. PoB holt Änderungen aus dem Spiel nicht von selbst: Dort nochmal auf Passive Tree and Jewels und Items and Skills klicken, dann Strg+S.','Nothing new in the file. PoB does not fetch changes from the game by itself: click Passive Tree and Jewels and Items and Skills again there, then Ctrl+S.')}</p>`;
function render(){
  const el=$('me');if(!el)return;const B=C.B(),st=C.st();
  if(!ch){el.innerHTML=`<div class="mchead"><h2>${L('Mein Charakter','My character')}</h2><p class="mute">${L(`Hol deinen Charakter aus Path of Building rein. Dann siehst du, was bei dir schon zu ${esc(B.name)} passt und was du als Nächstes machen solltest.`,`Bring in your character from Path of Building. You’ll see what already matches ${esc(B.name)} and what to do next.`)}</p></div>
   <div class="grid2 mctop"><div class="box"><div class="lab">${L('So kommst du an die Daten','How to get the data')}</div>${steps()}</div><div class="box mcdrop"><div class="lab">${L('Und hier rein damit','Then bring it in here')}</div>${inputHTML()}<p class="mute mcpriv">${L('Bleibt alles in deinem Browser, es wird nichts hochgeladen.','Everything stays in your browser, nothing is uploaded.')}</p></div></div>`;return}
  const R=analyse(B,st,ch),as=stFor(B,ch.lvl),T=(n,p,t)=>`<div class="mct s${p==null?3:p>=85?2:p>=50?1:0}"><span>${n}</span><b>${p==null?'–':p+' %'}</b><small>${t}</small></div>`;
  const cnt=(a,s)=>a.filter(x=>x.s===s).length,vb=R.val.filter(x=>x[2]<2).length,vn=R.val.filter(x=>x[2]!==3).length;
  const top=R.classOk?R.todo:R.todo.filter(t=>t.p===98||t.p===92||t.p===78);
  let o=`<div class="mcbar"><div><h2>${esc(ch.asc&&ch.asc!=='None'?ch.asc:ch.cls)}, Level ${ch.lvl}</h2><p class="mute">${src&&src.name?esc(src.name)+' · ':''}${src&&src.mod?`${L('in PoB gespeichert','saved in PoB')} ${when(src.mod)}`:`${L('eingelesen','loaded')} ${src?when(src.at):''}`}${dirH&&!lost?` · <span class="mclive">${L('aktualisiert sich von selbst','updates by itself')}</span>`:''}</p>${statusHTML()}</div>
   <div class="mcbtns">${dirH?`<button class="mcb main" data-a="pull">${L('Neu laden','Reload')}</button>`:''}${!dirH&&dirOk()&&src&&src.mod?`<button class="mcb main" data-a="file">${L('Datei verbinden','Connect file')}</button>`:''}<button class="mcb" data-a="other">${L('Anderer Charakter','Other character')}</button></div></div><div id="mc-other"${msg?'':' hidden'}>${inputHTML()}<button class="mcl" data-a="del">${L('Charakter hier entfernen','Remove character')}</button><details class="mch"><summary>${L('Wie ging das nochmal in PoB?','How did that work in PoB again?')}</summary>${steps()}</details></div>`;
  if(!R.classOk){const alt=D.builds.filter(b=>b.kind!=='alt'&&b.cls.split(' · ').slice(-1)[0]===ch.asc);
    o+=`<div class="mcwarn"><b>${L(`Das ist ein ${esc(R.want)}-Build, du spielst ${esc(ch.asc&&ch.asc!=='None'?ch.asc:ch.cls)}.`,`This is a ${esc(R.want)} build, you play ${esc(ch.asc&&ch.asc!=='None'?ch.asc:ch.cls)}.`)}</b><span>${alt.length?L('Der Vergleich passt also nur grob. Nimm lieber einen von diesen:','So the comparison is only rough. Better pick one of these:'):L('Der Vergleich passt also nur grob. Einen Build für deine Klasse gibt es im Planer gerade nicht.','So the comparison is only rough. The planner has no build for your class right now.')}</span>${alt.map(b=>`<button class="mcb" data-build="${b.id}">${esc(b.name)}</button>`).join('')}</div>`}
  o+=`<p class="mccmp">${L('Verglichen mit','Compared with')} <b>${esc(B.name)}, ${esc(B.stages[st])}</b>. ${st===as?L('Das ist der Abschnitt für dein Level.','That is the section for your level.'):`<button class="mcl" data-a="fit">${L(`Zu deinem Level passt ${esc(B.stages[as])}`,`${esc(B.stages[as])} fits your level`)}</button>`}</p>`;
  o+=`<div class="mcts">${T(L('Ausrüstung','Gear'),R.pct.gear,L(`${cnt(R.gear,2)} von ${R.gear.length} Teilen passen`,`${cnt(R.gear,2)} of ${R.gear.length} items fit`))}${T('Skills',R.pct.skills,L(`${cnt(R.skills,2)} von ${R.skills.length} passen`,`${cnt(R.skills,2)} of ${R.skills.length} fit`))}${T(L('Skilltree','Skill tree'),R.pct.tree,L(`${R.tree.big-R.tree.miss.length} von ${R.tree.big} großen Punkten`,`${R.tree.big-R.tree.miss.length} of ${R.tree.big} notables`))}${T('Ascendancy',R.pct.asc,R.asc.all.length?L(`${R.asc.ok.length} von ${R.asc.all.length} Punkten`,`${R.asc.ok.length} of ${R.asc.all.length} notables`):L('kommt erst später','comes later'))}${T(L('Werte','Stats'),vn?Math.round(100*R.val.filter(x=>x[2]!==3).reduce((a,x)=>a+x[2]/2,0)/vn):null,vb?L(`${vb} ${vb===1?'Wert ist':'Werte sind'} zu niedrig`,`${vb} too low`):L('sieht gut aus','looks good'))}</div>`;
  const li=t=>`<li><div><b>${esc(t.t)}</b><span>${esc(t.h)}</span></div><div class="mcg">${t.url?`<a class="tradebtn" href="${esc(t.url)}" target="_blank" rel="noopener">${L('Auf Trade suchen','Search on Trade')}</a>`:''}${t.go?`<button class="mcl" data-go="${t.go}">${L('Im Plan zeigen','Show in plan')}</button>`:t.sk?`<button class="mcl" data-v="skills">${L('Im Plan zeigen','Show in plan')}</button>`:t.tr!=null?`<button class="mcl" data-tr="${t.tr}">${L('Im Tree zeigen','Show in tree')}</button>`:t.as?`<button class="mcl" data-v="asc">${L('Im Plan zeigen','Show in plan')}</button>`:''}</div></li>`;
  o+=`<section class="box mctodo"><div class="lab">${L('Mach das als Nächstes','Do this next')}</div>${top.length?`<ol>${top.slice(0,5).map(li).join('')}</ol>${top.length>5?`<details class="mch"><summary>${L(`Noch ${top.length-5} Sachen, die weniger wichtig sind`,`${top.length-5} more, less important`)}</summary><ol start="6">${top.slice(5).map(li).join('')}</ol></details>`:''}`:`<p style="margin:0">${L('Nichts offen. Du bist komplett auf dem Stand vom Plan.','Nothing left. You match the plan completely.')}</p>`}</section>`;
  if(B.combo)o+=`<details class="mch"><summary>${L('So spielst du den Build','How to play the build')}</summary><ol class="mcst mcplay">${B.combo.map(x=>`<li><span>${esc(x)}</span></li>`).join('')}</ol></details>`;
  o+=`<h3 class="mch3">${L('Werte','Stats')}</h3>${R.val.length?`<div class="mcv">${R.val.map(x=>`<div class="s${x[2]}"><span>${esc(x[0])}</span><b>${esc(x[1])}</b><small>${esc(x[3])}</small></div>`).join('')}</div><p class="mute mcfn">${L('Von PoB ausgerechnet. Kann leicht von der Anzeige im Spiel abweichen, im Zweifel zählt das Spiel.','Calculated by PoB. May differ slightly from the game, when in doubt trust the game.')}</p>`:`<p class="mute">${L('PoB hat keine Werte mitgespeichert.','PoB did not save any stats.')}</p>`}`;
  o+=`<h3 class="mch3">${L('Ausrüstung','Gear')}</h3>${R.sw?`<p class="mute mcfn">${L('Deine Waffen-Sets sind andersrum als im Plan. Das ist egal, ich hab sie passend verglichen. Achte nur drauf, dass die Skills dem richtigen Set zugewiesen sind.','Your weapon sets are the other way round compared to the plan. That is fine, they were matched up. Just make sure your skills are assigned to the right set.')}</p>`:''}<div class="mcl2">${R.gear.map(r=>`<div class="mcr s${r.s}"><img src="${esc(r.g.img)}" alt="" loading="lazy"><div><small>${esc(r.nm)}</small><b>${r.it?esc(r.it.name):L('leer','empty')}</b>${r.it&&r.it.base&&r.it.base!==r.it.name?`<small>${esc(r.it.base)}</small>`:''}${notes(r.n)}</div><em>${r.it?r.lb||LV[r.s]:L('leer','empty')}</em></div>`).join('')}</div>`;
  o+=`<h3 class="mch3">Skills</h3><div class="mcl2">${R.skills.map(r=>`<div class="mcr s${r.s}"><img src="${esc(r.m.i)}" alt="" loading="lazy"><div><small>${esc(r.role)}</small><b>${esc(r.m.n)}</b>${notes(r.n)}</div><em>${r.h?LV[r.s]:L('fehlt','missing')}</em></div>`).join('')}</div>${R.xs.length?`<p class="mute mcfn">${L('Hast du drin, steht aber nicht im Plan: ','You use these, but they are not in the plan: ')}${esc(R.xs.join(', '))}.</p>`:''}`;
  const nb=(i,k)=>`<li><button data-tr="${i}">${k&&k[3]?`<img src="${esc(k[3])}" alt="" loading="lazy">`:'<i></i>'}<span><b>${esc(N[i][3])}</b><small>${esc(N[i][4].replace(/\n/g,' · '))}</small></span></button></li>`;
  o+=`<h3 class="mch3">${L('Skilltree','Skill tree')}</h3>${R.tree.has&&R.tree.simple?`<p class="mute mcfn">${L('Du nutzt keine Waffen-Set-Punkte. Deshalb zählt hier nur der einfache Tree, Punkte nur für Waffen-Set 2 lass ich weg.','You don’t use weapon set points. So only the simple tree counts here, points just for weapon set 2 are left out.')}</p>`:''}${!R.tree.has?`<p class="mute">${L('Kein Skilltree im Import.','No skill tree in the import.')}</p>`:`<div class="grid2"><div class="box"><div class="lab">${R.tree.miss.length?L('Fehlt dir noch','Still missing'):L('Alle großen Punkte drin','You have all notables')}</div><ul class="mctn">${R.tree.miss.map(x=>nb(x[0],x[1])).join('')}</ul></div><div class="box"><div class="lab">${L('Hast du, steht nicht im Plan','You have these, not in the plan')}</div>${R.tree.extra.length?`<p class="mute mcfn">${L('Wenn dir Punkte fehlen, hol sie dir zuerst hier.','If you need points, take them from here first.')}</p><ul class="mctn">${R.tree.extra.map(i=>nb(i)).join('')}</ul>`:`<p class="mute" style="margin:0">${L('Nichts, alles nach Plan.','Nothing, all according to plan.')}</p>`}</div></div>`}`;
  el.innerHTML=o}
document.addEventListener('dragover',e=>{if(C.view()==='me')e.preventDefault()});
document.addEventListener('drop',async e=>{if(C.view()!=='me')return;e.preventDefault();const f=e.dataTransfer.files[0],t=e.dataTransfer.getData('text');if(f){const it=[...e.dataTransfer.items].find(x=>x.kind==='file'),hp=it&&it.getAsFileSystemHandle?it.getAsFileSystemHandle():null,tx=f.name?f:null;let h=null;try{h=await hp}catch(x){}if(h)link(h);else if(tx){await unlink();load(await tx.text(),tx.name.replace(/\.xml$/i,''),false,tx.lastModified)}}else if(t){await unlink();load(t)}});
$('me').addEventListener('change',async e=>{if(e.target.id==='mc-file'&&e.target.files[0]){const f=e.target.files[0];await unlink();await load(await f.text(),f.name.replace(/\.xml$/i,''),false,f.lastModified)}});
$('me').addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;const d=b.dataset;
  if(d.go)return C.goGear(d.go);if(d.tr)return C.goTree(+d.tr);if(d.v)return C.go(d.v);if(d.build)return C.goBuild(d.build);
  if(d.a==='dir')connect();else if(d.a==='pull')pull(true);else if(d.a==='file')chooseFile();
  else if(d.a==='code'){const x=$('mc-code');x.hidden=!x.hidden;if(!x.hidden)$('mc-ta').focus()}
  else if(d.a==='read'){const v=$('mc-ta').value;unlink();load(v,L('Code','code'))}
  else if(d.a==='other'){const x=$('mc-other');x.hidden=!x.hidden}
  else if(d.a==='fit')C.setStage(stFor(C.B(),ch.lvl));
  else if(d.a==='del'){unlink();ch=null;raw='';src=null;msg='';try{localStorage.removeItem(KEY)}catch(x){}render()}});
return {render,fit:()=>{if(ch)return stFor(C.B(),ch.lvl)},load,test:(x,B,st)=>analyse(B,st,parse(x))}};
