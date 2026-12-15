"use strict";
(() => {
  const read = id => JSON.parse(document.getElementById(id).textContent);
  const list = read("glossary");
  const pages = read("pagination");
  const guide = document.body.classList.contains("guide");
  const flow = document.body.classList.contains("flow");
  const normalized = c => ({"µ":"μ","∆":"Δ","𝑖":"i"})[c] || c;
  const special = {
    diffd:["d","Differential of the quantity that follows.","main1"],
    calA:["𝒜","Class of admissible executions with closed dollar ledgers before the turnover cap is imposed.","main7"],
    calC:["𝒞","Crisis score. The smaller of the mean log loss and the loss at the specified coverage rank.","main4"],
    calE:["ℰ","Aggregate price coordinate obtained by adding the individual price coordinates.","main3"],
    calF:["ℱ","Feasible continuations from the current state before imposing a turnover cap or requiring the target.","main9"],
    calH:["ℋ","Cumulative gross shares traded across all assets.","fgh2"],
    calK:["𝒦","Terminal states where all dollar ledgers close and the required crisis score is reached.","main9"],
    calL:["ℒ","Turnover lower bound for reaching the required number of assets, based on their activity shortfalls.","be7"],
    calP:["𝒫","Signed area of the closed dollar path, obtained by integrating the net ledger against gross activity. Units are dollars squared.","main5"],
    calR:["ℛ","Ratio of direct selling pressure to recovery below the benchmark.","be1"],
    calS:["𝒮","Source term in the radial equation, determined by the direction of the price vector.","fgh1"],
    calU:["𝒰","Upper bound on the crisis score attainable within the remaining turnover budget.","main9"],
    calZ:["𝒵","Closed trading histories on the given graph with unit paired turnover.","main7"],
    sfC:["C","Trading class. C₀ allows simultaneous buying and selling at a node. C₁ allows only one direction at a time.","main2"],
    sfL:["L","Lipschitz bound for the response or the controlled vector field on the stated interval.","be2"],
    frD:["𝔇","Distance to crisis. The infimum of additional paired turnover needed to meet the loss target and close all ledgers.","main9"],
    bbR:["ℝ","Set of real numbers.","main1"],
    bfX:["X","Vector of the net dollar ledgers of all assets.","main2"],
    bfA:["A","Vector of the gross dollar activities of all assets.","main2"]
  };
  const samplePage={main1:1,main2:3,main3:4,main4:4,main5:6,main6:10,main7:13,main8:16,main9:18,
    be1:23,be2:54,be3:26,be4:29,be5:32,be6:33,be7:35,be8:61,
    fgh1:37,fgh2:40,fgh3:41,fgh4:44,fgh5:62,fgh6:64,fgh7:66,fgh8:68};
  const byLetter=new Map();
  for(const row of list){
    const key=normalized(row[0]);
    if(!byLetter.has(key)) byLetter.set(key,[]);
    byLetter.get(key).unshift(row);
  }
  function explain(node) {
    const letter=normalized(node.dataset.letter||node.textContent.trim());
    const sheet=node.closest(".sheet");
    let page=sheet ? Number(sheet.dataset.page) : Number(node.closest("[data-folio]")?.dataset.folio||1);
    let section;
    if(guide) {
      let group=node.closest(".symbolset")?.id;
      if(sheet){
        const y=node.getBoundingClientRect().top;
        const candidates=Object.keys(pages).filter(key=>pages[key]<=page);
        group=candidates.reverse().find(key=>document.getElementById(key)?.getBoundingClientRect().top<=y);
      }
      section=group?.split(":")[1];
      page=samplePage[section]||1;
    }
    const type=node.dataset.var;
    const styled=special[type+letter];
    if(styled) return styled;
    const candidates=byLetter.get(letter)||[];
    const inRange=r=>r[3]<=page&&page<=r[4];
    const row=(section && (candidates.find(r=>r[2]===section&&inRange(r)) ||
                           candidates.find(r=>r[2]===section))) || candidates.find(inRange);
    if(!row)return null;
    // Use the position relative to the baseline to distinguish a subscript
    // from a separate term or a power. The page view uses SVG coordinates.
    const next=node.nextElementSibling;
    let sub, power;
    if(sheet && node.matches("text") && next?.matches("text")){
      const here=node.transform.baseVal, there=next.transform.baseVal;
      const a=here[0].matrix, b=there[0].matrix;
      const size=here[1].matrix.d*100, dy=(b.f-a.f)/size;
      if(b.e>=a.e && b.e-a.e<1.6*size && there[1].matrix.d*100<size*.95){
        if(dy>0 && dy<.8)sub=next.textContent.trim();
        if(dy<0 && dy>-.95)power=true;
      }
    } else if(flow && next?.matches(".msupsub")){
      const base=node.getBoundingClientRect();
      for(const glyph of next.querySelectorAll(".mord,.mbin,.mopen")){
        if(glyph.children.length)continue;
        if(glyph.getBoundingClientRect().top<base.top)power=true;
        else if(!sub)sub=glyph.textContent;
      }
    }
    if(letter==="e" && power)return ["e","Base of the natural logarithm, approximately 2.71828.","main1"];
    if(letter==="X" && sub==="i")return ["Xᵢ","Net dollars bought in asset i. Dollar closure requires Xᵢ(T) = 0 for every asset.","main2"];
    if(letter==="A" && sub==="i")return ["Aᵢ","Gross dollar activity in asset i, counting both purchases and sales.","main2"];
    if(letter==="S" && sub==="i")return ["Sᵢ","Price of asset i in dollars per share.","main3"];
    if(letter==="M" && sub==="f")return ["M𝑓","Additional paired turnover used by a continuation from the current state.","main9"];
    if(letter==="p" && sub==="i" && (page>=12&&page<=17 || page>=30&&page<=34))return ["pᵢ","Signed area of asset i along a closed history of unit turnover.","main7"];
    if(letter==="D" && sub==="F")return ["Dꜰ","Benchmark dollar scale F²/g(F). Dividing dollar flows by this scale makes them dimensionless.","main3"];
    return [letter,row[1],row[2]];
  }

  if(flow){
    let page=1;
    for(const el of document.querySelectorAll("article [id],article .katex")){
      if(el.id && pages[el.id])page=pages[el.id];
      if(!el.classList.contains("katex"))continue;
      el.dataset.folio=page;
      for(const node of el.querySelectorAll(".katex-html .mord,.katex-html .mop")){
        if(node.children.length) continue;
        // KaTeX can merge adjacent italic letters into a single span.
        if(node.classList.contains("mathnormal") && [...node.textContent].length>1){
          const letters=[...node.textContent];
          if(letters.every(c=>byLetter.has(normalized(c)))){
            node.replaceChildren(...letters.map(c=>{
              const glyph=document.createElement("span");
              glyph.dataset.var="i";glyph.textContent=c;return glyph;
            }));
          }
          continue;
        }
        if([...node.textContent].length!==1) continue;
        const names={mathnormal:"i",mathcal:"cal",mathfrak:"fr",mathsf:"sf",mathbb:"bb",mathbf:"bf",boldsymbol:"bf"};
        const style=Object.keys(names).find(k=>node.classList.contains(k));
        if(style)node.dataset.var=names[style];
        else if(node.textContent==="d")node.dataset.var="diff";
        else if(/[ΦΨΓΘΛ∆Δ∂ℓ]/.test(node.textContent))node.dataset.var="i";
      }
    }
  }
  const popup=document.createElement("aside");
  popup.id="symbol-tip";
  popup.setAttribute("aria-live","polite");
  popup.hidden=true;
  popup.innerHTML='<strong></strong><button aria-label="Close definition" type="button">×</button><p></p><a>Notation guide ↗</a>';
  document.body.append(popup);
  let active=null,timer;
  function hide(){clearTimeout(timer);popup.hidden=true;active=null;}
  function show(node) {
    clearTimeout(timer);
    if(active===node) return;
    const info=explain(node);
    if(!info){hide();return;}
    active=node;
    const [name,message,group]=info;
    popup.querySelector("strong").textContent=name;
    popup.querySelector("p").textContent=message;
    popup.querySelector("a").href="guide-flow.html#sym:"+group;
    popup.hidden=false;
    const rect=node.getBoundingClientRect();
    const x=rect.left+rect.width/2-popup.offsetWidth/2;
    const y=rect.top-popup.offsetHeight-6;
    const ceiling=document.querySelector("header").offsetHeight;
    popup.style.left=Math.max(8,Math.min(x,innerWidth-popup.offsetWidth-10))+"px";
    popup.style.top=Math.max(4,Math.min(y>ceiling?y:rect.bottom+6,innerHeight-popup.offsetHeight-8))+"px";
  }
  document.addEventListener("pointerover",e=>{
    if(e.pointerType==="touch")return;
    const node=e.target.closest("[data-var]");
    if(node) show(node);
    else if(popup.contains(e.target))clearTimeout(timer);
    else if(active){clearTimeout(timer);timer=setTimeout(hide,200);}
  });
  document.addEventListener("click",e=>{
    const node=e.target.closest("[data-var]");
    if(node)show(node);
    else if(!popup.contains(e.target)||e.target.closest("button"))hide();
  });
  document.addEventListener("keydown",e=>{if(e.key==="Escape")hide();});
  window.addEventListener("scroll",hide,{passive:true});
  window.addEventListener("resize",hide);
  document.documentElement.addEventListener("pointerleave",e=>{if(e.pointerType!=="touch")hide();});
})();
