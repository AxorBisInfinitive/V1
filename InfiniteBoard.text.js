'use strict';

const BoardText=(()=>{
  const HB='https://cdn.jsdelivr.net/npm/harfbuzzjs@1.6.4/dist/index.mjs';
  const BIDI='https://cdn.jsdelivr.net/npm/bidi-js@1.0.3/dist/bidi.mjs';
  const FONT='https://raw.githubusercontent.com/notofonts/noto-cjk/Sans2.004/Sans/SubsetOTF/SC/NotoSansSC-Regular.otf';
  const family='InfiniteBoard Outline';
  let loading=null;

  function load() {
    if(loading)return loading;
    const signal=AbortSignal.timeout(45000);
    const deadline=new Promise((_,reject)=>signal.addEventListener('abort',()=>reject(signal.reason),{once:true}));
    const assets=Promise.all([import(HB),import(BIDI),fetch(FONT,{signal}).then(r=>{
      if(!r.ok)throw Error(`Font HTTP ${r.status}`);
      return r.arrayBuffer();
    })]);
    loading=Promise.race([assets,deadline]).then(async ([hb,bidi,bytes])=>{
      const css=new FontFace(family,bytes);
      document.fonts.add(await css.load());
      return createLayout(hb,bidi.default(),bytes);
    }).catch(error=>{loading=null;throw error;});
    return loading;
  }

  const scripts=[
    ['Latn',/\p{Script=Latin}/u],['Hani',/\p{Script=Han}/u],['Hira',/\p{Script=Hiragana}/u],
    ['Kana',/\p{Script=Katakana}/u],['Hang',/\p{Script=Hangul}/u],['Bopo',/\p{Script=Bopomofo}/u],
    ['Grek',/\p{Script=Greek}/u],['Cyrl',/\p{Script=Cyrillic}/u],
    ['Hebr',/\p{Script=Hebrew}/u],['Arab',/\p{Script=Arabic}/u]
  ];
  function runsOf(text,bidi) {
    const embedding=bidi.getEmbeddingLevels(text,'ltr'),owners=[];
    let pos=0,run;
    for(const char of text) {
      const level=embedding.levels[pos],script=scripts.find(([,pattern])=>pattern.test(char))?.[0];
      if(!run||run.level!==level||(script&&run.script&&run.script!==script)) {
        run={start:pos,end:pos,level,script};
      }
      run.script??=script;
      for(let i=0;i<char.length;i++)owners[pos+i]=run;
      pos+=char.length;run.end=pos;
    }
    return [...new Set(bidi.getReorderedIndices(text,embedding).map(i=>owners[i]))];
  }

  function createLayout(hb,bidi,bytes) {
    const font=new hb.Font(new hb.Face(new hb.Blob(bytes),0));
    const upem=font.face.upem;
    const {ascender,descender}=font.hExtents(),cache=new Map();
    function outline(codepoint) {
      let result=cache.get(codepoint);
      if(result)return result;
      const contours=[];
      let contour;
      for(const {type,values} of font.glyphToJson(codepoint)) {
        if(type==='Z')continue;
        const points=[];
        for(let i=0;i<values.length;i+=2) {
          const x=values[i],y=-values[i+1];
          points.push([x,y]);
        }
        if(type==='M') {contour={start:points[0],edges:[]};contours.push(contour);}
        else contour.edges.push(points);
      }
      result=BoardOutline.geometry(contours);
      cache.set(codepoint,result);
      return result;
    }
    return {
      upem,ascender,descender,
      shape(text) {
        const glyphs=[];
        let width=0,x0=0,y0=0,x1=0,y1=0;
        for(const {start,end,level,script} of runsOf(text,bidi)) {
          const buffer=new hb.Buffer();
          buffer.addText(text,start,end-start);
          buffer.setDirection(level%2?hb.Direction.RTL:hb.Direction.LTR);
          if(script)buffer.setScript(script);
          buffer.setLanguage('zh-cn');
          buffer.guessSegmentProperties();
          hb.shape(font,buffer);
          for(const {codepoint,xAdvance,xOffset,yOffset} of buffer.getGlyphInfosAndPositions()) {
            const glyph=outline(codepoint),x=width+xOffset,y=-yOffset;
            if(glyph.contours.length) {
              x0=Math.min(x0,x+glyph.x0);x1=Math.max(x1,x+glyph.x1);
              y0=Math.min(y0,y+glyph.y0);y1=Math.max(y1,y+glyph.y1);
              glyphs.push({x,y,glyph});
            }
            width+=xAdvance;
          }
        }
        return {glyphs,width,x0,y0,x1,y1};
      }
    };
  }
  return {family,load};
})();

const BoardOutline=(()=>{
  function geometry(contours) {
    let x0=Infinity,y0=Infinity,x1=-Infinity,y1=-Infinity;
    function bound([x,y]) {
      if(!Number.isFinite(x)||!Number.isFinite(y))throw Error('Invalid outline coordinate');
      x0=Math.min(x0,x);y0=Math.min(y0,y);x1=Math.max(x1,x);y1=Math.max(y1,y);
    }
    for(const {start,edges} of contours) {
      bound(start);
      for(const edge of edges)for(const point of edge)bound(point);
    }
    return {contours,x0,y0,x1,y1};
  }

  // A finite Number is an exact dyadic rational. Keep world/glyph sums exact
  // until the final conversion to fixed-point device coordinates.
  const bits=new DataView(new ArrayBuffer(8));
  const SHIFT=24, ONE=1n<<BigInt(SHIFT), FLAT=ONE/32n;
  function dyadic(value) {
    if(!value)return [0n,0];
    if(Number.isSafeInteger(value))return [BigInt(value),0];
    bits.setFloat64(0,value);
    const raw=bits.getBigUint64(0),exponent=Number((raw>>52n)&2047n);
    const mantissa=(raw&((1n<<52n)-1n))|(exponent?1n<<52n:0n);
    return [value<0?-mantissa:mantissa,exponent?exponent-1075:-1074];
  }
  function sum(a,b) {
    const exponent=Math.min(a[1],b[1]);
    return [(a[0]<<BigInt(a[1]-exponent))+(b[0]<<BigInt(b[1]-exponent)),exponent];
  }
  const product=(a,b)=>[a[0]*b[0],a[1]+b[1]];
  function fixed([mantissa,exponent]) {
    const shift=exponent+SHIFT;
    if(shift>=0)return mantissa<<BigInt(shift);
    const places=BigInt(-shift);
    return (mantissa+(1n<<(places-1n)))>>places;
  }
  function axis(origin,camera,period,unit,scale,center) {
    const base=sum(sum(dyadic(origin),dyadic(-camera)),dyadic(period));
    const zoom=dyadic(scale),offset=sum(product(base,zoom),dyadic(center));
    const step=product(dyadic(unit),zoom);
    return value=>fixed(sum(offset,product(step,dyadic(value))));
  }
  const abs=x=>x<0n?-x:x;
  const midpoint=(a,b)=>[(a[0]+b[0])>>1n,(a[1]+b[1])>>1n];
  function flatten(points,out,box) {
    const stack=[points];
    while(stack.length) {
      const p=stack.pop(),end=p.at(-1);
      if(p.every(q=>q[0]<box[0])||p.every(q=>q[0]>box[2])||
         p.every(q=>q[1]<box[1])||p.every(q=>q[1]>box[3])||
         p.slice(2).every((q,i)=>abs(q[0]+p[i][0]-2n*p[i+1][0])<=FLAT&&
           abs(q[1]+p[i][1]-2n*p[i+1][1])<=FLAT)) {
        out.push(end);continue;
      }
      const left=[p[0]],right=[end];
      let level=p;
      while(level.length>1) {
        level=level.slice(1).map((q,i)=>midpoint(level[i],q));
        left.push(level[0]);right.push(level.at(-1));
      }
      stack.push(right.reverse(),left);
    }
  }
  function clip(points,box) {
    for(const [axis,edge,sign] of [[0,box[0],1n],[1,box[1],1n],[0,box[2],-1n],[1,box[3],-1n]]) {
      if(!points.length)break;
      const other=1-axis,next=[];
      let a=points.at(-1),inA=(a[axis]-edge)*sign>=0n;
      for(const b of points) {
        const inB=(b[axis]-edge)*sign>=0n;
        if(inA!==inB) {
          const cross=[];
          cross[axis]=edge;
          cross[other]=a[other]+(b[other]-a[other])*(edge-a[axis])/(b[axis]-a[axis]);
          next.push(cross);
        }
        if(inB)next.push(b);
        a=b;inA=inB;
      }
      points=next;
    }
    return points;
  }
  let mask;
  function draw(ctx,s,v,shiftX,shiftY,color) {
    const px=axis(s.x,v.cx,shiftX,s.outlineUnit,v.scale,v.w/2);
    const py=axis(s.y,v.cy,shiftY,s.outlineUnit,v.scale,v.h/2);
    const box=[-2n*ONE,-2n*ONE,BigInt(v.w+2)*ONE,BigInt(v.h+2)*ONE];
    const paths=[],place=([a,b])=>[Number(a)/Number(ONE),Number(b)/Number(ONE)];
    let x0=v.w,y0=v.h,x1=0,y1=0;
    for(const {x,y,glyph,rule='nonzero',opacity=1} of s.layout.glyphs) {
      const limits=[px(x+glyph.x0),py(y+glyph.y0),px(x+glyph.x1),py(y+glyph.y1)];
      if(limits[2]<box[0]||limits[0]>box[2]||limits[3]<box[1]||limits[1]>box[3])continue;
      const path=new Path2D(),project=([u,w])=>[px(u+x),py(w+y)];
      let visible=false;
      for(const {start,edges} of glyph.contours) {
        let head=project(start);
        const points=[head];
        for(const edge of edges) {
          const rest=edge.map(project);
          flatten([head,...rest],points,box);
          head=rest.at(-1);
        }
        // Clip the closed contour, not individual edges, to keep its winding
        // even when the entire viewport lies inside a glyph or its hole.
        const polygon=clip(points,box);
        if(polygon.length<3)continue;
        path.moveTo(...place(polygon[0]));
        for(let i=1;i<polygon.length;i++)path.lineTo(...place(polygon[i]));
        path.closePath();
        visible=true;
      }
      if(visible) {
        paths.push({path,rule,opacity});
        x0=Math.min(x0,Number(limits[0])/Number(ONE));y0=Math.min(y0,Number(limits[1])/Number(ONE));
        x1=Math.max(x1,Number(limits[2])/Number(ONE));y1=Math.max(y1,Number(limits[3])/Number(ONE));
      }
    }
    if(!paths.length)return;
    const x=Math.max(0,Math.floor(x0)-1),y=Math.max(0,Math.floor(y0)-1);
    const w=Math.min(v.w,Math.ceil(x1)+1)-x,h=Math.min(v.h,Math.ceil(y1)+1)-y;
    if(w<=0||h<=0)return;
    // Independent SVG fills take their union before the scene is inverted.
    // Bound temporary memory without changing the device-pixel alignment.
    const band=Math.min(h,Math.max(1,Math.floor(4*1024*1024/w)));
    mask??=document.createElement('canvas');
    if(mask.width<w||mask.width>Math.max(256,w*2))mask.width=w;
    if(mask.height<band||mask.height>Math.max(128,band*2)||mask.width*mask.height>4*1024*1024)
      mask.height=Math.min(band,Math.floor(4*1024*1024/mask.width));
    const target=mask.getContext('2d');
    const rows=Math.min(band,mask.height);
    for(let offset=0;offset<h;offset+=rows) {
      const n=Math.min(rows,h-offset);
      target.setTransform(1,0,0,1,0,0);
      target.clearRect(0,0,w,n);
      target.setTransform(1,0,0,1,-x,-y-offset);
      target.fillStyle=color;
      for(const {path,rule,opacity} of paths) {
        target.globalAlpha=opacity;target.fill(path,rule);
      }
      ctx.drawImage(mask,0,0,w,n,x,y+offset,w,n);
    }
  }
  return {geometry,draw};
})();
