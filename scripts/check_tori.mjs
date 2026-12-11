// Run with node scripts/check_tori.mjs.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { runInNewContext } from "node:vm";

const read = file => readFileSync(new URL("../docs/"+file,import.meta.url),"utf8");
const source = read("tori.html").match(/<script id="geometry">([\s\S]*?)<\/script>/)[1];
const {models,triangles,development,projected,overlaps,sub,dot,cross,tau,camera,project,chart,roundMesh,opening,sightDepth} =
  runInNewContext(source+"\n({models,triangles,development,projected,overlaps,sub,dot,cross,tau,camera,project,chart,roundMesh,opening,sightDepth})");
const appendix = read("eight-vertex-origami-tori.tex").split("\\label{sec:facelists}")[1].split("\\end{tabular}")[0];
const rows = [...appendix.matchAll(/\\texttt\{([0-7 ]+)\}/g)].map(m => m[1]);
assert.equal(rows.length,2*models.length);

const near = (a,b) => assert.ok(Math.abs(a-b)<1e-9, `Expected ${b}, got ${a}`);
const distance = (a,b) => Math.hypot(...sub(a,b));
const point = (face,id) => face.points[face.ids.indexOf(id)];
const volume = ([a,b,c,d]) => dot(sub(b,a),cross(sub(c,a),sub(d,a)));

// In general position a segment pierces a disjoint triangle exactly when
// their endpoints and corners are the opposite sign classes of the affine circuit.
function checkEmbedding(model) {
  const faces = triangles(model);
  const edges = new Set();
  for (const {ids} of faces) {
    ids.forEach((a,i) => {
      const edge = String(a)+ids[(i+1)%3];
      assert.ok(!edges.has(edge));
      edges.add(edge);
    });
  }
  for (const edge of edges) {
    const [a,b] = Array.from(edge,Number);
    assert.ok(edges.has(String(b)+a));
    if (a>b) continue;
    for (const {ids} of faces) {
      if (ids.includes(a) || ids.includes(b)) continue;
      const p = [a,b,...ids].map(id => model.vertices[id]);
      const signs = p.map((_,i) => {
        const det = volume(p.filter((_,j) => i!==j));
        assert.ok(Math.abs(det)>1e-8,"Coplanar or nearly coplanar points");
        return Math.sign(det)*(-1)**i;
      });
      assert.ok(signs[0]!==signs[1] || signs.slice(2).includes(signs[0]),
        `Type ${model.type}, edge ${edge} crosses face ${ids.join("")}`);
    }
  }
}

function checkMotion(model,net) {
  const {parents,at,plane} = net;
  const end = projected(at(1),plane);
  for (let step=0; step<=50; ++step) {
    const faces = at(step/50);
    faces.forEach((face,i) => {
      const parent = faces[parents[i]];
      if (parent) assert.equal(face.ids.filter(id => parent.ids.includes(id)).length,2);
      face.ids.forEach((a,j) => {
        const b = face.ids[(j+1)%3];
        const p = point(face,a);
        if (step===0) near(distance(p,model.vertices[a]),0);
        near(distance(p,point(face,b)),distance(model.vertices[a],model.vertices[b]));
        if (parent && parent.ids.includes(a)) near(distance(p,point(parent,a)),0);
      });
    });
  }
  for (const {points} of end) {
    const [a,b,c] = points;
    for (const p of points) near(p[2],a[2]);
    near(a[2],end[0].points[0][2]);
    assert.ok(cross(sub(b,a),sub(c,a))[2]>0);
  }
  return end;
}

function checkSquare(faces) {
  let area = 0;
  const copies = new Map();
  for (const face of faces) {
    const [a,b,c] = face.points;
    area += cross(sub(b,a),sub(c,a))[2]/2;
    face.ids.forEach((id,i) => {
      const next = face.ids[(i+1)%3];
      const twin = faces.find(f => f!==face && f.ids.includes(id) && f.ids.includes(next));
      const shift = sub(point(twin,id),point(face,id));
      near(distance(shift,sub(point(twin,next),point(face,next))),0);
      const p = point(face,id);
      if (!copies.has(id)) copies.set(id,p);
      for (const x of sub(p,copies.get(id))) near(x,Math.round(x));
    });
  }
  near(area,1);
  // Only nearby integer translates can meet the bounding box of the net.
  const extent = k => {
    const coords = faces.flatMap(f => f.points.map(p => p[k]));
    return Math.ceil(Math.max(...coords)-Math.min(...coords));
  };
  const w = extent(0), h = extent(1);
  for (let x=0; x<=w; x++) {
    for (let y=x===0 ? 1 : -h; y<=h; y++) {
      const translated = faces.map(f => ({points:f.points.map(([a,b,z]) => [a+x,b+y,z])}));
      assert.equal(overlaps([...faces,...translated]).length,0,`Net overlaps translate (${x}, ${y})`);
    }
  }
}

function checkHole(model) {
  const {center,radius} = model.hole;
  const axes = camera(model.hole);
  // From an oblique angle, only points closer to the camera can mask the line.
  const view = camera(model);
  const origin = project(view,center), direction = project(view,axes[2]);
  const depth = sightDepth(origin,direction);
  for (const t of [-1,0,1]) {
    const [x,y,z] = origin.map((a,i) => a+t*direction[i]);
    near(depth([x,y,z]),0);
    assert.ok(depth([x,y,z+radius])>0 && depth([x,y,z-radius])<0);
  }

  const xy = model.vertices.map(p => project(axes,sub(p,center)).slice(0,2));
  const det = ([x,y],[u,v]) => x*v-y*u;
  const chartFaces = [], graph = xy.map(() => []);
  assert.ok(radius>0);
  const {left,right} = opening(model);
  assert.ok(Number.isFinite(left) && Number.isFinite(right) && left<=-radius && right>=radius);
  for (const {ids} of triangles(model)) {
    const points = chart(model,ids);
    chartFaces.push({ids,points:points.map(p => [...p,0])});
    const sides = ids.map((id,i) => {
      const j = (i+1)%3, next = ids[j];
      const a = xy[id], b = xy[next], edge = sub(b,a);
      const t = Math.max(0,Math.min(1,-dot(a,edge)/dot(edge,edge)));
      const clearance = Math.hypot(a[0]+t*edge[0],a[1]+t*edge[1]);
      assert.ok(clearance>=radius,`Hole axis too close to edge ${id}${next}`);
      if (a[1]*b[1]<0) {
        const crossing = det(a,b)/edge[1];
        assert.ok(crossing<=left+1e-10 || crossing>=right-1e-10,"An edge blocks the marked slit");
      }
      const du = sub(points[j],points[i]);
      assert.ok(du.every(x => Math.abs(x)<.5));
      const turn = Math.atan2(det(a,b),dot(a,b))/tau;
      graph[id].push([next,turn,du[0]]);
      return det(a,b);
    });
    // The projected origin lies outside the triangle, so the nearest
    // point is on its boundary and the edge clearances suffice.
    assert.ok(Math.min(...sides)<0 && Math.max(...sides)>0);
    const [a,b,c] = points;
    assert.ok(det(sub(b,a),sub(c,a))>0);
  }
  assert.equal(overlaps(chartFaces).length,0);
  checkSquare(chartFaces);

  // Compare winding around the sight line with longitude on the round
  // torus along every cycle closed by a spanning tree path.
  const path = new Map([[0,[0,0]]]);
  let encircles = false;
  for (const [id,[turn,u]] of path) {
    for (const [next,dt,du] of graph[id]) {
      if (!path.has(next)) path.set(next,[turn+dt,u+du]);
      const [prev,v] = path.get(next);
      const winding = turn+dt-prev;
      near(winding,Math.round(winding));
      near(winding,u+du-v);
      if (Math.abs(winding)>.5) encircles = true;
    }
  }
  assert.equal(path.size,model.vertices.length);
  assert.ok(encircles,"The line must pass through a noncontractible loop");
  const mesh = roundMesh(model);
  assert.equal(mesh.corners.length,model.vertices.length);
  for (const {p:[x,y,z]} of mesh.vertices) near(Math.hypot(Math.hypot(x,y)-1,z),.39);
}

for (const [index,model] of models.entries()) {
  assert.equal(model.type,index+1);
  assert.equal(model.faces,rows.slice(2*index,2*index+2).join(" "));
  assert.equal(!!model.period,model.type>=3);
  checkEmbedding(model);
  checkHole(model);
  const whole = checkMotion(model,development(model,0,false));
  assert.equal(overlaps(whole).length,0);
  if (model.period) checkSquare(whole);

  const angles = model.vertices.map((_,id) => {
    const net = development(model,id,true);
    const flat = checkMotion(model,net);
    const incident = triangles(model).filter(f => f.ids.includes(id));
    const names = faces => faces.map(f => f.ids.join("")).sort().join(" ");
    assert.equal(names(flat),names(incident));
    const {sum,sectors} = net.ring;
    const origin = point(flat[0],id);
    const ray = (i,j) => sub(point(flat[i],j),origin);
    sectors.forEach(({id:neighbor,start,angle},i) => {
      near(distance(point(flat[i],id),origin),0);
      const u = ray(i,neighbor), v = ray(i,sectors[(i+1)%sectors.length].id);
      near(Math.atan2(cross(u,v)[2],dot(u,v)),angle);
      near(u[0]/Math.hypot(...u),Math.cos(net.ring.start+start));
      near(u[1]/Math.hypot(...u),Math.sin(net.ring.start+start));
    });
    assert.equal(overlaps(flat).length>0,sum>tau+1e-9);
    if (model.period) near(sum,tau);
    return sum;
  });
  near(angles.reduce((s,a) => s+a),Math.PI*whole.length);
  if (!model.period) assert.ok(Math.min(...angles)<tau-.1 && Math.max(...angles)>tau+.1);
  console.log(`Type ${model.type} passed`);
}
