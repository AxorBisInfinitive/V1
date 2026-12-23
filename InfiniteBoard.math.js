'use strict';

// Compile MathJax's SVG once, in formula coordinates. The board paints the
// resulting contours without asking the SVG renderer to scale them.
const BoardMath=(()=>{
  const NUMBER='[+-]?(?:\\d+(?:\\.\\d*)?|\\.\\d+)(?:[eE][+-]?\\d+)?';
  const numbers=value=>Array.from(value.matchAll(new RegExp(NUMBER,'g')),m=>Number(m[0]));
  const identity=[1,0,0,1,0,0];
  const move=(x=0,y=0)=>[1,0,0,1,x,y];
  const scale=(x,y=x)=>[x,0,0,y,0,0];
  const apply=([a,b,c,d,e,f],[x,y])=>[a*x+c*y+e,b*x+d*y+f];
  function multiply(a,b) {
    const [x,y]=apply(a,[b[4],b[5]]);
    return [a[0]*b[0]+a[2]*b[1],a[1]*b[0]+a[3]*b[1],
      a[0]*b[2]+a[2]*b[3],a[1]*b[2]+a[3]*b[3],x,y];
  }
  function transforms(value) {
    let result=identity;
    for(const [,name,args] of value.matchAll(/([a-zA-Z]+)\s*\(([^()]*)\)/g)) {
      const n=numbers(args),[x,y]=n,angle=x*Math.PI/180;
      let m;
      if(name==='matrix'&&n.length===6)m=n;
      else if(name==='translate')m=move(x,y);
      else if(name==='scale')m=scale(x,y);
      else if(name==='rotate') {
        const c=Math.cos(angle),s=Math.sin(angle);
        m=multiply(move(y,n[2]),multiply([c,s,-s,c,0,0],move(-(y||0),-(n[2]||0))));
      } else if(name==='skewX')m=[1,0,Math.tan(angle),1,0,0];
      else if(name==='skewY')m=[1,Math.tan(angle),0,1,0,0];
      else throw Error(`Unsupported formula transform: ${name}`);
      result=multiply(result,m);
    }
    return result;
  }
  function pathContours(d) {
    const tokens=d.match(new RegExp(`${NUMBER}|[a-zA-Z]`,'g'))||[];
    const arity={M:2,L:2,H:1,V:1,Q:4,T:2,C:6,S:4,A:7};
    const contours=[];
    let command,contour,point=[0,0],control=null,prev='';
    for(let i=0;i<tokens.length;) {
      if(/^[A-Za-z]$/.test(tokens[i]))command=tokens[i++];
      if(!command)throw Error('Invalid formula path');
      const upper=command.toUpperCase(),relative=command!==upper;
      if(upper==='Z') {
        if(!contour)throw Error('Invalid formula path closure');
        contour.closed=true;point=contour.start;control=null;prev='Z';command=null;continue;
      }
      const count=arity[upper];
      if(!count||i+count>tokens.length)throw Error(`Unsupported formula path: ${command}`);
      const values=tokens.slice(i,i+=count).map(Number);
      if(!values.every(Number.isFinite))throw Error('Invalid formula path coordinate');
      const [x,y]=point,at=(a,b)=>relative?[x+a,y+b]:[a,b];
      const reflect=()=>control?[2*x-control[0],2*y-control[1]]:point;
      let edge;
      switch(upper) {
        case 'M':
          point=at(...values);contour={start:point,edges:[],closed:false};contours.push(contour);
          command=relative?'l':'L';break;
        case 'L':edge=[at(...values)];break;
        case 'H':edge=[[values[0]+(relative?x:0),y]];break;
        case 'V':edge=[[x,values[0]+(relative?y:0)]];break;
        case 'Q':edge=[at(...values),at(...values.slice(2))];break;
        case 'T':edge=[prev==='Q'||prev==='T'?reflect():point,at(...values)];break;
        case 'C':edge=[at(...values),at(...values.slice(2)),at(...values.slice(4))];break;
        case 'S':edge=[prev==='C'||prev==='S'?reflect():point,at(...values),at(...values.slice(2))];break;
        case 'A': {
          const end=at(...values.slice(5));
          if(!contour)throw Error('Invalid formula path');
          contour.edges.push(...arc(point,end,...values));
          point=end;break;
        }
      }
      control=edge?.length>1?edge.at(-2):null;
      if(edge) {
        if(!contour)throw Error('Invalid formula path');
        contour.edges.push(edge);point=edge.at(-1);
      }
      prev=upper;
    }
    return contours;
  }
  function arc(start,end,rx,ry,rotation,large,sweep) {
    rx=Math.abs(rx);ry=Math.abs(ry);
    if(!rx||!ry)return [[end]];
    if(start[0]===end[0]&&start[1]===end[1])return [];
    const phi=rotation*Math.PI/180,c=Math.cos(phi),s=Math.sin(phi);
    const dx=(start[0]-end[0])/2,dy=(start[1]-end[1])/2;
    const x=c*dx+s*dy,y=-s*dx+c*dy;
    const ratio=Math.hypot(x/rx,y/ry);
    if(ratio>1){rx*=ratio;ry*=ratio;}
    const normalized=(x/rx)**2+(y/ry)**2;
    const k=(large===sweep?-1:1)*Math.sqrt(Math.max(0,1/normalized-1));
    const u=k*rx*y/ry,v=-k*ry*x/rx;
    const cx=c*u-s*v+(start[0]+end[0])/2,cy=s*u+c*v+(start[1]+end[1])/2;
    const begin=Math.atan2((y-v)/ry,(x-u)/rx),finish=Math.atan2((-y-v)/ry,(-x-u)/rx);
    let span=finish-begin;
    if(sweep&&span<0)span+=2*Math.PI;
    if(!sweep&&span>0)span-=2*Math.PI;
    const edges=arcEdges(cx,cy,rx,ry,c,s,begin,span);
    edges.at(-1)[2]=end;
    return edges;
  }
  function arcEdges(cx,cy,rx,ry,c,s,begin,span) {
    const count=Math.max(1,Math.ceil(Math.abs(span)/(Math.PI/16))),step=span/count;
    const t=4/3*Math.tan(step/4),edges=[];
    const map=(x,y)=>[cx+c*rx*x-s*ry*y,cy+s*rx*x+c*ry*y];
    for(let i=0;i<count;i++) {
      const a=begin+i*step,b=a+step,p=Math.cos(a),q=Math.sin(a),u=Math.cos(b),v=Math.sin(b);
      edges.push([map(p-t*q,q+t*p),map(u+t*v,v-t*u),map(u,v)]);
    }
    return edges;
  }
  const polygon=points=>({start:points[0],edges:points.slice(1).map(point=>[point]),closed:true});
  function ellipse(cx,cy,rx,ry,reverse=false) {
    return {start:[cx+rx,cy],edges:arcEdges(cx,cy,rx,ry,1,0,0,(reverse?-2:2)*Math.PI),closed:true};
  }
  function strokeContours(contour,width,cap,join,dashes,dashOffset,miterLimit) {
    const half=width/2;
    const points=[contour.start],tolerance=Math.min(.025,width/128);
    for(const edge of contour.edges) {
      const stack=[[points.at(-1),...edge]];
      while(stack.length) {
        const p=stack.pop();
        if(p.slice(2).every((q,i)=>Math.hypot(q[0]-2*p[i+1][0]+p[i][0],q[1]-2*p[i+1][1]+p[i][1])<=tolerance)) {
          points.push(p.at(-1));continue;
        }
        const a=[p[0]],b=[p.at(-1)];
        let row=p;
        while(row.length>1) {
          row=row.slice(1).map(([x,y],i)=>[(x+row[i][0])/2,(y+row[i][1])/2]);
          a.push(row[0]);b.push(row.at(-1));
        }
        stack.push(b.reverse(),a);
      }
    }
    if(contour.closed)points.push(points[0]);
    const shapes=[],circle=([x,y])=>ellipse(x,y,half,half);
    function addStrokePolygon(points) {
      const [x,y]=points[0];
      let area=0;
      for(let i=1;i+1<points.length;i++) {
        const [a,b]=points[i],[c,d]=points[i+1];
        area+=(a-x)*(d-y)-(c-x)*(b-y);
      }
      if(area)shapes.push(polygon(area<0?points.reverse():points));
    }
    function capAt(p,tx,ty,sign) {
      if(cap==='round')shapes.push(circle(p));
      else if(cap==='square') {
        const [x,y]=p,nx=-ty*half,ny=tx*half,dx=tx*half*sign,dy=ty*half*sign;
        addStrokePolygon([[x+nx,y+ny],[x+nx+dx,y+ny+dy],[x-nx+dx,y-ny+dy],[x-nx,y-ny]]);
      }
    }
    const segments=[];
    for(let i=1;i<points.length;i++) {
      const a=points[i-1],b=points[i],dx=b[0]-a[0],dy=b[1]-a[1],len=Math.hypot(dx,dy);
      if(len)segments.push({a,b,len,tx:dx/len,ty:dy/len});
    }
    function section(a,b,tx,ty) {
      const nx=-ty*half,ny=tx*half;
      addStrokePolygon([[a[0]+nx,a[1]+ny],[a[0]-nx,a[1]-ny],[b[0]-nx,b[1]-ny],[b[0]+nx,b[1]+ny]]);
    }
    function joinAt(p,prev,next) {
      const cross=prev.tx*next.ty-prev.ty*next.tx;
      if(Math.abs(cross)<1e-12)return;
      if(join==='round'){shapes.push(circle(p));return;}
      const side=Math.sign(cross),[x,y]=p;
      const a=[x+prev.ty*half*side,y-prev.tx*half*side];
      const b=[x+next.ty*half*side,y-next.tx*half*side];
      const t=((b[0]-a[0])*next.ty-(b[1]-a[1])*next.tx)/cross;
      const m=[a[0]+prev.tx*t,a[1]+prev.ty*t];
      addStrokePolygon(join==='miter'&&Math.hypot(m[0]-x,m[1]-y)<=miterLimit*half?[p,a,m,b]:[p,a,b]);
    }
    if(!segments.length){if(cap==='round')shapes.push(circle(points[0]));return shapes;}
    if(dashes.some(n=>n>0)) {
      if(dashes.length%2)dashes=[...dashes,...dashes];
      const period=dashes.reduce((a,b)=>a+b,0);
      let index=0,used=((dashOffset%period)+period)%period;
      while(used>dashes[index]){used-=dashes[index];index=(index+1)%dashes.length;}
      let penDown=false,previous=null,end=null;
      for(const seg of segments) {
        const {a,len,tx,ty}=seg,at=u=>[a[0]+tx*u,a[1]+ty*u];
        for(let pos=0;pos<len;) {
          const available=dashes[index]-used,amount=Math.min(len-pos,available);
          if(index%2===0) {
            if(amount>0) {
              if(penDown)joinAt(at(pos),previous,seg);else capAt(at(pos),tx,ty,-1);
              end=at(pos+amount);section(at(pos),end,tx,ty);penDown=true;previous=seg;
            } else if(dashes[index]===0&&cap==='round')shapes.push(circle(at(pos)));
            if(amount===available&&penDown){capAt(end,tx,ty,1);penDown=false;}
          }
          pos+=amount;
          if(amount===available){index=(index+1)%dashes.length;used=0;}
          else used+=amount;
        }
      }
      if(penDown)capAt(end,previous.tx,previous.ty,1);
    } else {
      segments.forEach((seg,i)=>{
        const {a,b,tx,ty}=seg;
        section(a,b,tx,ty);
        if(i||contour.closed)joinAt(a,segments.at(i-1),seg);
        else capAt(a,tx,ty,-1);
        if(i===segments.length-1&&!contour.closed)capAt(b,tx,ty,1);
      });
    }
    return shapes;
  }
  function compile(svg,font) {
    const view=numbers(svg.getAttribute('viewBox')||'');
    if(view.length!==4||!view.every(Number.isFinite)||view[2]<0||view[3]<0)throw Error('Invalid formula viewBox');
    const [vx,vy,width,height]=view;
    const layout={glyphs:[],x0:0,y0:0,x1:width,y1:height};
    function add(contours,m,rule,opacity) {
      if(!contours.length||opacity<=0)return;
      const glyph=BoardOutline.geometry(contours.map(({start,edges})=>({
        start:apply(m,start),edges:edges.map(edge=>edge.map(p=>apply(m,p)))
      })));
      layout.glyphs.push({x:0,y:0,glyph,rule,opacity});
      layout.x0=Math.min(layout.x0,glyph.x0);layout.y0=Math.min(layout.y0,glyph.y0);
      layout.x1=Math.max(layout.x1,glyph.x1);layout.y1=Math.max(layout.y1,glyph.y1);
    }
    function visit(el,parent,style) {
      const tag=el.localName,get=name=>el.style?.getPropertyValue(name)||el.getAttribute(name)||'';
      const num=(name,d=0)=>get(name)?parseFloat(get(name)):d;
      if(get('display')==='none'||get('visibility')==='hidden'||['title','desc','defs','style'].includes(tag))return;
      if(get('clip-path')||get('mask')||get('filter'))throw Error(`Unsupported formula effect on <${tag}>`);
      const m=multiply(parent,transforms(get('transform')));
      const attrs={...style};
      for(const name of Object.keys(attrs))if(get(name))attrs[name]=get(name);
      attrs.opacity=style.opacity*Math.max(0,Math.min(1,num('opacity',1)));
      if(!attrs.opacity)return;
      if(![attrs.fill,attrs.stroke].every(paint=>!paint.startsWith('url(')))
        throw Error('Unsupported formula paint');
      if(tag==='svg'||tag==='g') {
        let space=m;
        if(tag==='svg'&&el!==svg) {
          const box=numbers(get('viewBox'));
          if(box.length!==4||!get('width')||!get('height')||['width','height','x','y'].some(n=>get(n).includes('%')))
            throw Error('Unsupported nested formula viewport');
          const x=num('x'),y=num('y'),w=num('width'),h=num('height');
          const align=get('preserveAspectRatio')||'xMidYMid meet';
          let sx=w/box[2],sy=h/box[3],dx=0,dy=0;
          if(align!=='none') {
            sx=sy=align.includes('slice')?Math.max(sx,sy):Math.min(sx,sy);
            dx=(w-box[2]*sx)*(align.includes('xMax')?1:align.includes('xMid')?.5:0);
            dy=(h-box[3]*sy)*(align.includes('YMax')?1:align.includes('YMid')?.5:0);
          }
          space=multiply(m,multiply(move(x+dx,y+dy),multiply(scale(sx,sy),move(-box[0],-box[1]))));
        }
        for(const child of el.children)visit(child,space,attrs);
        return;
      }
      let contours=[],oval=null;
      if(tag==='path')contours=pathContours(get('d'));
      else if(tag==='rect') {
        const x=num('x'),y=num('y'),w=num('width'),h=num('height');
        if(w<=0||h<=0)return;
        const rx=Math.min(w/2,num('rx',num('ry'))),ry=Math.min(h/2,num('ry',num('rx')));
        contours=rx&&ry?pathContours(`M ${x+rx} ${y} H ${x+w-rx} A ${rx} ${ry} 0 0 1 ${x+w} ${y+ry}
          V ${y+h-ry} A ${rx} ${ry} 0 0 1 ${x+w-rx} ${y+h} H ${x+rx} A ${rx} ${ry} 0 0 1 ${x} ${y+h-ry}
          V ${y+ry} A ${rx} ${ry} 0 0 1 ${x+rx} ${y} Z`):
          [polygon([[x,y],[x+w,y],[x+w,y+h],[x,y+h]])];
      } else if(tag==='line')contours=[{start:[num('x1'),num('y1')],edges:[[[num('x2'),num('y2')]]]}];
      else if(tag==='polygon'||tag==='polyline') {
        const n=numbers(get('points')),points=n.filter((_,i)=>i%2===0).map((x,i)=>[x,n[2*i+1]]);
        if(!points.length)return;
        contours=[{...polygon(points),closed:tag==='polygon'}];
      } else if(tag==='circle'||tag==='ellipse') {
        oval=[num('cx'),num('cy'),num('rx',num('r')),num('ry',num('r'))];
        if(oval[2]<=0||oval[3]<=0)return;
        contours=[ellipse(...oval)];
      } else if(tag==='text') {
        if(el.children.length)throw Error('Unsupported nested formula text');
        if(!el.textContent||attrs.fill==='none'||attrs.fill==='transparent')return;
        const shaped=font.shape(el.textContent),em=num('font-size',1000)/font.upem;
        const align=get('text-anchor'),offset=align==='end'?shaped.width:align==='middle'?shaped.width/2:0;
        const text=multiply(m,multiply(move(num('x')+num('dx')-offset*em,num('y')+num('dy')),scale(em)));
        for(const {x,y,glyph} of shaped.glyphs)
          add(glyph.contours,multiply(text,move(x,y)),'nonzero',attrs.opacity*Number(attrs['fill-opacity']));
        return;
      } else throw Error(`Unsupported formula element: <${tag}>`);
      let weight=num('stroke-width',parseFloat(attrs['stroke-width']));
      let dash=numbers(attrs['stroke-dasharray']),cap=attrs['stroke-linecap'];
      if(el.hasAttribute('data-frame')||el.hasAttribute('data-line')) {
        attrs.fill='none';weight=num('stroke-thickness',70);
        if(el.classList.contains('mjx-dashed')&&!dash.length)dash=[140];
        if(el.classList.contains('mjx-dotted')){if(!dash.length)dash=[0,140];cap='round';}
      }
      if(dash.some(n=>!Number.isFinite(n)||n<0))throw Error('Invalid formula dash pattern');
      if(tag!=='line'&&attrs.fill!=='none'&&attrs.fill!=='transparent')
        add(contours,m,attrs['fill-rule'],attrs.opacity*Number(attrs['fill-opacity']));
      if(attrs.stroke!=='none'&&attrs.stroke!=='transparent'&&weight>0) {
        const alpha=attrs.opacity*Number(attrs['stroke-opacity']);
        if(oval&&oval[2]===oval[3]&&!dash.length) {
          const [cx,cy,r]=oval,inside=r-weight/2,outside=r+weight/2;
          add(inside>0?[ellipse(cx,cy,outside,outside),ellipse(cx,cy,inside,inside,true)]:
            [ellipse(cx,cy,outside,outside)],m,'nonzero',alpha);
        } else {
          const shapes=contours.flatMap(contour=>strokeContours(contour,weight,cap,attrs['stroke-linejoin'],dash,
            parseFloat(attrs['stroke-dashoffset']),Number(attrs['stroke-miterlimit'])));
          add(shapes,m,'nonzero',alpha);
        }
      }
    }
    visit(svg,move(-vx,-vy),{
      fill:'black',stroke:'none',opacity:1,'fill-rule':'nonzero','fill-opacity':'1','stroke-opacity':'1',
      'stroke-width':'1','stroke-dasharray':'none','stroke-dashoffset':'0',
      'stroke-linecap':'butt','stroke-linejoin':'miter','stroke-miterlimit':'4'
    });
    if(!width&&layout.glyphs.length)throw Error('Invalid formula width');
    return {layout,width:width||1};
  }
  return {compile};
})();
