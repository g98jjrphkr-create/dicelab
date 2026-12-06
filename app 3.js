(() => {
  'use strict';

  const $ = (id) => document.getElementById(id);
  const state = { raw: null, clean: null, rawStats: null, cleanStats: null, diagnostics: null, simulation: null, viewQ: [0.91, -0.22, 0.18, 0.28], drag: null, toastTimer: null };
  const V = {
    add:(a,b)=>[a[0]+b[0],a[1]+b[1],a[2]+b[2]], sub:(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]],
    mul:(a,s)=>[a[0]*s,a[1]*s,a[2]*s], dot:(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2],
    cross:(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]],
    len:(a)=>Math.hypot(a[0],a[1],a[2]), norm:(a)=>{const l=Math.hypot(a[0],a[1],a[2])||1;return[a[0]/l,a[1]/l,a[2]/l];}
  };
  const toast = (message) => { const el=$('toast'); el.textContent=message; el.classList.add('show'); clearTimeout(state.toastTimer); state.toastTimer=setTimeout(()=>el.classList.remove('show'),2600); };
  const fmt = (n,d=1) => Number.isFinite(n) ? n.toLocaleString('de-DE',{minimumFractionDigits:d,maximumFractionDigits:d}) : '—';
  const fileStem = (name) => name.replace(/\.[^.]+$/,'');

  function parseSTL(buffer) {
    const view = new DataView(buffer); const byteLength=buffer.byteLength;
    if(byteLength>=84){ const count=view.getUint32(80,true); if(84+count*50===byteLength){
      const vertices=[]; const faces=[]; let offset=84;
      for(let i=0;i<count;i++){offset+=12;const face=[];for(let j=0;j<3;j++){face.push(vertices.length);vertices.push([view.getFloat32(offset,true),view.getFloat32(offset+4,true),view.getFloat32(offset+8,true)]);offset+=12;}faces.push(face);offset+=2;}
      return {vertices,faces};
    }}
    const text=new TextDecoder().decode(buffer); const matches=[...text.matchAll(/vertex\s+([-+\d.eE]+)\s+([-+\d.eE]+)\s+([-+\d.eE]+)/gi)];
    if(matches.length<3 || matches.length%3!==0) throw new Error('Das STL-Modell konnte nicht gelesen werden.');
    const vertices=[],faces=[];for(let i=0;i<matches.length;i+=3){const face=[];for(let j=0;j<3;j++){const m=matches[i+j];face.push(vertices.length);vertices.push([+m[1],+m[2],+m[3]]);}faces.push(face);}return {vertices,faces};
  }
  function parseOBJ(buffer) {
    const text=new TextDecoder().decode(buffer); const vertices=[],faces=[];
    for(const line0 of text.split(/\r?\n/)){const line=line0.trim();if(!line||line.startsWith('#'))continue;const p=line.split(/\s+/);
      if(p[0]==='v'&&p.length>=4){const v=[+p[1],+p[2],+p[3]];if(v.every(Number.isFinite))vertices.push(v);}
      else if(p[0]==='f'&&p.length>=4){const ids=p.slice(1).map(token=>{const n=parseInt(token.split('/')[0],10);return n<0?vertices.length+n:n-1;});if(ids.every(i=>i>=0&&i<vertices.length)){for(let i=1;i<ids.length-1;i++)faces.push([ids[0],ids[i],ids[i+1]]);}}
    }
    if(!vertices.length||!faces.length)throw new Error('Die OBJ-Datei enthält kein lesbares Dreiecks-Mesh.');return {vertices,faces};
  }
  function parsePLY(buffer) {
    const bytes=new Uint8Array(buffer);let headerEnd=-1,markerLength=0;
    for(let i=0;i<bytes.length-10;i++){if(bytes[i]===101&&bytes[i+1]===110&&bytes[i+2]===100&&bytes[i+3]===95&&bytes[i+4]===104&&bytes[i+5]===101&&bytes[i+6]===97&&bytes[i+7]===100&&bytes[i+8]===101&&bytes[i+9]===114){headerEnd=i+10;if(bytes[headerEnd]===13&&bytes[headerEnd+1]===10){headerEnd+=2;markerLength=12;}else if(bytes[headerEnd]===10){headerEnd++;markerLength=11;}break;}}
    if(headerEnd<0)throw new Error('PLY-Header nicht gefunden.');
    const header=new TextDecoder().decode(bytes.slice(0,headerEnd));const lines=header.split(/\r?\n/);const format=(header.match(/format\s+(\S+)/)||[])[1];
    const typeMap={char:['getInt8',1],int8:['getInt8',1],uchar:['getUint8',1],uint8:['getUint8',1],short:['getInt16',2],int16:['getInt16',2],ushort:['getUint16',2],uint16:['getUint16',2],int:['getInt32',4],int32:['getInt32',4],uint:['getUint32',4],uint32:['getUint32',4],float:['getFloat32',4],float32:['getFloat32',4],double:['getFloat64',8],float64:['getFloat64',8]};
    const elements=[];let current=null;
    for(const line of lines){const p=line.trim().split(/\s+/);if(p[0]==='element'){current={name:p[1],count:+p[2],props:[]};elements.push(current);}else if(p[0]==='property'&&current){if(p[1]==='list')current.props.push({list:true,countType:p[2],itemType:p[3],name:p[4]});else current.props.push({list:false,type:p[1],name:p[2]});}}
    const vertices=[],faces=[];
    if(format==='ascii'){
      const body=new TextDecoder().decode(bytes.slice(headerEnd)).trim().split(/\r?\n/);let row=0;
      for(const el of elements){for(let n=0;n<el.count;n++){const vals=(body[row++]||'').trim().split(/\s+/);let k=0,v=[],face=null;
        for(const prop of el.props){if(!prop.list){const val=+vals[k++];if(el.name==='vertex'&&['x','y','z'].includes(prop.name))v[['x','y','z'].indexOf(prop.name)]=val;}
          else{const len=+vals[k++];const items=vals.slice(k,k+len).map(Number);k+=len;if(el.name==='face'&&!face)face=items;}}
        if(el.name==='vertex')vertices.push(v);if(el.name==='face'&&face&&face.length>=3){for(let i=1;i<face.length-1;i++)faces.push([face[0],face[i],face[i+1]]);}
      }}
    } else if(format==='binary_little_endian'){
      const view=new DataView(buffer);let offset=headerEnd;
      const read=(type)=>{const t=typeMap[type];if(!t)throw new Error('Unbekannter PLY-Datentyp: '+type);const value=view[t[0]](offset,true);offset+=t[1];return value;};
      for(const el of elements){for(let n=0;n<el.count;n++){let v=[],face=null;for(const prop of el.props){if(!prop.list){const val=read(prop.type);if(el.name==='vertex'&&['x','y','z'].includes(prop.name))v[['x','y','z'].indexOf(prop.name)]=val;}
          else{const len=read(prop.countType),items=[];for(let j=0;j<len;j++)items.push(read(prop.itemType));if(el.name==='face'&&!face)face=items;}}
        if(el.name==='vertex')vertices.push(v);if(el.name==='face'&&face&&face.length>=3){for(let i=1;i<face.length-1;i++)faces.push([face[0],face[i],face[i+1]]);}
      }}
    } else throw new Error('Unterstützt werden ASCII-PLY und Binary-Little-Endian-PLY.');
    if(!vertices.length||!faces.length)throw new Error('Die PLY-Datei enthält kein lesbares Dreiecks-Mesh.');return {vertices,faces};
  }

  // ZIP / glTF import: loads a .gltf plus its external .bin files from one ZIP archive.
  const ZIP_MAX_INPUT = 180 * 1024 * 1024;
  const ZIP_MAX_TOTAL_UNCOMPRESSED = 320 * 1024 * 1024;
  const GLTF_MAX_VERTICES = 1200000;

  function normalizeArchivePath(path) {
    const parts = [];
    for (const part of path.replace(/\\/g, '/').split('/')) {
      if (!part || part === '.') continue;
      if (part === '..') { if (!parts.length) throw new Error('Das GLTF-Archiv enthält einen ungültigen Dateipfad.'); parts.pop(); }
      else parts.push(part);
    }
    return parts.join('/');
  }

  async function unzipFiles(buffer) {
    if (buffer.byteLength > ZIP_MAX_INPUT) throw new Error('Das ZIP-Archiv ist größer als 180 MB. Bitte exportiere ein kleineres Modell.');
    const bytes = new Uint8Array(buffer), view = new DataView(buffer);
    const min = Math.max(0, bytes.length - 65557);
    let eocd = -1;
    for (let i = bytes.length - 22; i >= min; i--) {
      if (view.getUint32(i, true) === 0x06054b50) { eocd = i; break; }
    }
    if (eocd < 0) throw new Error('Das ZIP-Archiv ist beschädigt oder unvollständig.');
    const entryCount = view.getUint16(eocd + 10, true);
    const centralSize = view.getUint32(eocd + 12, true);
    let offset = view.getUint32(eocd + 16, true);
    if (entryCount === 0xffff || centralSize === 0xffffffff || offset === 0xffffffff) throw new Error('ZIP64-Archive werden derzeit nicht unterstützt.');
    if (offset + centralSize > bytes.length) throw new Error('Das ZIP-Verzeichnis ist ungültig.');
    const files = new Map();
    let totalSize = 0;
    for (let i = 0; i < entryCount; i++) {
      if (offset + 46 > bytes.length || view.getUint32(offset, true) !== 0x02014b50) throw new Error('Das ZIP-Dateiverzeichnis konnte nicht gelesen werden.');
      const flags = view.getUint16(offset + 8, true);
      const method = view.getUint16(offset + 10, true);
      const compressedSize = view.getUint32(offset + 20, true);
      const uncompressedSize = view.getUint32(offset + 24, true);
      const nameLength = view.getUint16(offset + 28, true);
      const extraLength = view.getUint16(offset + 30, true);
      const commentLength = view.getUint16(offset + 32, true);
      const localOffset = view.getUint32(offset + 42, true);
      const nameBytes = bytes.slice(offset + 46, offset + 46 + nameLength);
      const rawName = new TextDecoder('utf-8').decode(nameBytes);
      offset += 46 + nameLength + extraLength + commentLength;
      if (rawName.endsWith('/')) continue;
      const name = normalizeArchivePath(rawName);
      if (!name) continue;
      if (flags & 1) throw new Error('Das ZIP-Archiv ist verschlüsselt. Bitte erstelle ein unverschlüsseltes ZIP.');
      if (uncompressedSize > ZIP_MAX_TOTAL_UNCOMPRESSED || totalSize + uncompressedSize > ZIP_MAX_TOTAL_UNCOMPRESSED) throw new Error('Das entpackte Archiv wäre zu groß (Limit: 320 MB).');
      if (localOffset + 30 > bytes.length || view.getUint32(localOffset, true) !== 0x04034b50) throw new Error('Eine ZIP-Datei ist beschädigt: ' + name);
      const localNameLength = view.getUint16(localOffset + 26, true);
      const localExtraLength = view.getUint16(localOffset + 28, true);
      const dataStart = localOffset + 30 + localNameLength + localExtraLength;
      const dataEnd = dataStart + compressedSize;
      if (dataEnd > bytes.length) throw new Error('Eine ZIP-Datei ist unvollständig: ' + name);
      const compressed = bytes.slice(dataStart, dataEnd);
      let content;
      if (method === 0) content = compressed;
      else if (method === 8) {
        if (typeof DecompressionStream === 'undefined') throw new Error('Dein Browser kann dieses ZIP nicht entpacken. Bitte nutze eine aktuelle iOS-Version (Safari 16.4 oder neuer).');
        try {
          const stream = new Blob([compressed]).stream().pipeThrough(new DecompressionStream('deflate-raw'));
          content = new Uint8Array(await new Response(stream).arrayBuffer());
        } catch (err) {
          throw new Error('Eine ZIP-Datei konnte nicht entpackt werden (' + name + '). Bitte ZIP neu exportieren.');
        }
      } else throw new Error('ZIP-Komprimierungsmethode ' + method + ' wird nicht unterstützt. Bitte ein normales ZIP verwenden.');
      if (content.byteLength !== uncompressedSize) throw new Error('Die entpackte Dateigröße stimmt nicht: ' + name);
      totalSize += content.byteLength;
      files.set(name, content);
    }
    if (!files.size) throw new Error('Das ZIP-Archiv ist leer.');
    return files;
  }

  function decodeDataUri(uri) {
    const comma = uri.indexOf(',');
    if (comma < 0) throw new Error('Ungültige GLTF-Data-URI.');
    const metadata = uri.slice(0, comma), data = uri.slice(comma + 1);
    if (/;base64/i.test(metadata)) {
      const binary = atob(data.replace(/\s/g, ''));
      const out = new Uint8Array(binary.length);
      for (let i = 0; i < binary.length; i++) out[i] = binary.charCodeAt(i);
      return out;
    }
    return new TextEncoder().encode(decodeURIComponent(data));
  }

  function resolveGltfResource(files, gltfPath, uri) {
    if (/^data:/i.test(uri)) return decodeDataUri(uri);
    if (/^[a-z][a-z0-9+.-]*:/i.test(uri) || uri.startsWith('/')) throw new Error('Externe Internet- oder absolute Dateipfade werden nicht geladen. Lege alle GLTF-Dateien ins ZIP-Archiv.');
    const cleanUri = decodeURIComponent(uri.split(/[?#]/)[0]);
    const base = gltfPath.includes('/') ? gltfPath.slice(0, gltfPath.lastIndexOf('/') + 1) : '';
    const path = normalizeArchivePath(base + cleanUri);
    const data = files.get(path);
    if (!data) throw new Error('Eine zum GLTF gehörende Datei fehlt im ZIP: ' + path + '. Bitte exportiere alle GLTF-Dateien gemeinsam.');
    return data;
  }

  const GLTF_COMPONENTS = {
    5120: { bytes: 1, get: 'getInt8', signed: true, max: 127 },
    5121: { bytes: 1, get: 'getUint8', max: 255 },
    5122: { bytes: 2, get: 'getInt16', signed: true, max: 32767 },
    5123: { bytes: 2, get: 'getUint16', max: 65535 },
    5125: { bytes: 4, get: 'getUint32', max: 4294967295 },
    5126: { bytes: 4, get: 'getFloat32' }
  };
  const GLTF_TYPE_SIZE = { SCALAR: 1, VEC2: 2, VEC3: 3, VEC4: 4, MAT2: 4, MAT3: 9, MAT4: 16 };

  function readGltfAccessor(gltf, accessorIndex, buffers) {
    const accessor = gltf.accessors && gltf.accessors[accessorIndex];
    if (!accessor) throw new Error('Das GLTF verweist auf einen ungültigen Daten-Accessor.');
    const component = GLTF_COMPONENTS[accessor.componentType], components = GLTF_TYPE_SIZE[accessor.type];
    if (!component || !components || !Number.isInteger(accessor.count) || accessor.count < 0) throw new Error('Ein GLTF-Accessor verwendet einen nicht unterstützten Datentyp.');
    const result = new Float64Array(accessor.count * components);
    const readFromView = (viewIndex, byteOffset, count, componentCount, target, targetOffset, strideOverride, componentType) => {
      const bv = gltf.bufferViews && gltf.bufferViews[viewIndex];
      if (!bv || !buffers[bv.buffer]) throw new Error('Eine GLTF-Buffer-View fehlt.');
      const comp = GLTF_COMPONENTS[componentType];
      if (!comp) throw new Error('GLTF-Komponententyp wird nicht unterstützt.');
      const data = buffers[bv.buffer], start = (bv.byteOffset || 0) + (byteOffset || 0);
      const stride = strideOverride || bv.byteStride || comp.bytes * componentCount;
      const last = count ? start + (count - 1) * stride + comp.bytes * componentCount : start;
      if (start < 0 || last > data.byteLength) throw new Error('GLTF-Datenbereich liegt außerhalb des BIN-Puffers.');
      const dv = new DataView(data.buffer, data.byteOffset, data.byteLength);
      for (let i = 0; i < count; i++) for (let c = 0; c < componentCount; c++) {
        let value = dv[comp.get](start + i * stride + c * comp.bytes, true);
        if (accessor.normalized && componentType !== 5126) value = comp.signed ? Math.max(value / comp.max, -1) : value / comp.max;
        target[targetOffset + i * componentCount + c] = value;
      }
    };
    if (accessor.bufferView !== undefined) readFromView(accessor.bufferView, accessor.byteOffset || 0, accessor.count, components, result, 0, 0, accessor.componentType);
    if (accessor.sparse) {
      const sparse = accessor.sparse;
      const indices = new Uint32Array(sparse.count);
      const indexView = gltf.bufferViews[sparse.indices.bufferView];
      if (!indexView) throw new Error('Sparse-Indizes im GLTF sind ungültig.');
      const indexComp = GLTF_COMPONENTS[sparse.indices.componentType];
      if (![5121, 5123, 5125].includes(sparse.indices.componentType)) throw new Error('Sparse-Indextyp wird nicht unterstützt.');
      const indexData = buffers[indexView.buffer], indexStart = (indexView.byteOffset || 0) + (sparse.indices.byteOffset || 0);
      const indexDv = new DataView(indexData.buffer, indexData.byteOffset, indexData.byteLength);
      for (let i = 0; i < sparse.count; i++) indices[i] = indexDv[indexComp.get](indexStart + i * indexComp.bytes, true);
      const sparseValues = new Float64Array(sparse.count * components);
      readFromView(sparse.values.bufferView, sparse.values.byteOffset || 0, sparse.count, components, sparseValues, 0, 0, accessor.componentType);
      for (let i = 0; i < sparse.count; i++) {
        if (indices[i] >= accessor.count) throw new Error('Sparse-Index liegt außerhalb des GLTF-Accessors.');
        for (let c = 0; c < components; c++) result[indices[i] * components + c] = sparseValues[i * components + c];
      }
    }
    return { data: result, components };
  }

  const mat4Identity = () => [1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1];
  function mat4Multiply(a, b) {
    const out = new Array(16).fill(0);
    for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++) for (let k = 0; k < 4; k++) out[c*4+r] += a[k*4+r] * b[c*4+k];
    return out;
  }
  function nodeMatrix(node) {
    if (node.matrix) return node.matrix.slice();
    const t = node.translation || [0,0,0], s = node.scale || [1,1,1], q = node.rotation || [0,0,0,1];
    const x=q[0], y=q[1], z=q[2], w=q[3], x2=x+x, y2=y+y, z2=z+z;
    return [
      (1-(y*y2+z*z2))*s[0], (x*y2+w*z2)*s[0], (x*z2-w*y2)*s[0], 0,
      (x*y2-w*z2)*s[1], (1-(x*x2+z*z2))*s[1], (y*z2+w*x2)*s[1], 0,
      (x*z2+w*y2)*s[2], (y*z2-w*x2)*s[2], (1-(x*x2+y*y2))*s[2], 0,
      t[0], t[1], t[2], 1
    ];
  }
  function transformGltfPoint(m, x, y, z) {
    return [m[0]*x + m[4]*y + m[8]*z + m[12], m[1]*x + m[5]*y + m[9]*z + m[13], m[2]*x + m[6]*y + m[10]*z + m[14]];
  }

  function parseGLTFDocument(gltf, embeddedBuffers = [], externalFiles = null, gltfPath = '') {
    if (!gltf || typeof gltf !== 'object') throw new Error('Das GLTF-Dokument ist ungültig.');
    if (gltf.asset && String(gltf.asset.version || '').split('.')[0] !== '2') throw new Error('Unterstützt wird glTF 2.0.');
    const extensions = gltf.extensionsRequired || [];
    const unsupported = extensions.filter(x => x === 'KHR_draco_mesh_compression' || x === 'EXT_meshopt_compression');
    if (unsupported.length) throw new Error('Dieses GLTF nutzt komprimierte Geometrie (' + unsupported.join(', ') + '). Bitte ohne Draco-/Meshopt-Kompression exportieren.');
    const buffers = [];
    for (let i = 0; i < (gltf.buffers || []).length; i++) {
      const spec = gltf.buffers[i];
      let data;
      if (spec.uri) {
        if (/^data:/i.test(spec.uri)) data = decodeDataUri(spec.uri);
        else if (externalFiles) data = resolveGltfResource(externalFiles, gltfPath, spec.uri);
        else throw new Error('Diese GLB-Datei verweist auf eine externe Datei (' + spec.uri + '). Bitte exportiere ein selbstständiges GLB oder lege die Datei zusammen mit allen Abhängigkeiten als GLTF-ZIP ab.');
      } else {
        data = embeddedBuffers[i];
        if (!data) throw new Error('Der GLTF-BIN-Datenblock fehlt. Die Datei ist möglicherweise beschädigt.');
      }
      if (spec.byteLength && data.byteLength < spec.byteLength) throw new Error('Ein GLTF-BIN-Datenblock ist kürzer als erwartet.');
      buffers.push(data);
    }
    const vertices = [], faces = [];
    function addMesh(meshIndex, worldMatrix) {
      const gltfMesh = gltf.meshes && gltf.meshes[meshIndex];
      if (!gltfMesh) throw new Error('Ein GLTF-Knoten verweist auf ein nicht vorhandenes Mesh.');
      for (const primitive of (gltfMesh.primitives || [])) {
        if (primitive.extensions && primitive.extensions.KHR_draco_mesh_compression) throw new Error('Draco-komprimierte Geometrie wird nicht unterstützt. Bitte ohne Draco-Kompression exportieren.');
        if (primitive.extensions && primitive.extensions.EXT_meshopt_compression) throw new Error('Meshopt-komprimierte Geometrie wird nicht unterstützt. Bitte ohne Meshopt-Kompression exportieren.');
        const posIndex = primitive.attributes && primitive.attributes.POSITION;
        if (posIndex === undefined) continue;
        const positions = readGltfAccessor(gltf, posIndex, buffers);
        if (positions.components !== 3) throw new Error('GLTF-Positionen müssen 3D-Vektoren sein.');
        if (vertices.length + positions.data.length / 3 > GLTF_MAX_VERTICES) throw new Error('Das Modell hat mehr als 1,2 Millionen Punkte. Bitte exportiere eine reduzierte Version.');
        const base = vertices.length;
        for (let i = 0; i < positions.data.length; i += 3) vertices.push(transformGltfPoint(worldMatrix, positions.data[i], positions.data[i+1], positions.data[i+2]));
        let indices;
        if (primitive.indices !== undefined) {
          const accessor = readGltfAccessor(gltf, primitive.indices, buffers);
          indices = Array.from(accessor.data, v => Math.trunc(v));
        } else indices = Array.from({length: positions.data.length / 3}, (_, i) => i);
        const mode = primitive.mode === undefined ? 4 : primitive.mode;
        if (mode === 4) {
          for (let i = 0; i + 2 < indices.length; i += 3) faces.push([base + indices[i], base + indices[i+1], base + indices[i+2]]);
        } else if (mode === 5) {
          for (let i = 0; i + 2 < indices.length; i++) faces.push(i % 2 ? [base + indices[i+1], base + indices[i], base + indices[i+2]] : [base + indices[i], base + indices[i+1], base + indices[i+2]]);
        } else if (mode === 6) {
          for (let i = 1; i + 1 < indices.length; i++) faces.push([base + indices[0], base + indices[i], base + indices[i+1]]);
        }
      }
    }
    function visitNode(index, parentMatrix, stack) {
      const node = gltf.nodes && gltf.nodes[index];
      if (!node) throw new Error('Das GLTF enthält einen ungültigen Szenenknoten.');
      if (stack.has(index)) throw new Error('Das GLTF enthält eine zyklische Knotenhierarchie.');
      const nextStack = new Set(stack); nextStack.add(index);
      const world = mat4Multiply(parentMatrix, nodeMatrix(node));
      if (node.mesh !== undefined) addMesh(node.mesh, world);
      for (const child of (node.children || [])) visitNode(child, world, nextStack);
    }
    if (gltf.nodes && gltf.nodes.length) {
      let roots = [];
      const sceneIndex = gltf.scene === undefined ? 0 : gltf.scene;
      const scene = gltf.scenes && gltf.scenes[sceneIndex];
      if (scene && scene.nodes) roots = scene.nodes;
      else {
        const childSet = new Set((gltf.nodes || []).flatMap(node => node.children || []));
        roots = gltf.nodes.map((_, i) => i).filter(i => !childSet.has(i));
      }
      for (const root of roots) visitNode(root, mat4Identity(), new Set());
    } else {
      for (let i = 0; i < (gltf.meshes || []).length; i++) addMesh(i, mat4Identity());
    }
    const mesh = { vertices, faces };
    validateMesh(mesh);
    return mesh;
  }

  function parseGLB(buffer) {
    if (buffer.byteLength < 20) throw new Error('Die GLB-Datei ist zu kurz oder beschädigt.');
    const view = new DataView(buffer);
    if (view.getUint32(0, true) !== 0x46546c67) throw new Error('Die Datei hat keinen gültigen GLB-Header.');
    const version = view.getUint32(4, true);
    if (version !== 2) throw new Error('Unterstützt werden GLB-Dateien im Format glTF 2.0.');
    const declaredLength = view.getUint32(8, true);
    if (declaredLength !== buffer.byteLength) throw new Error('Die angegebene GLB-Dateigröße stimmt nicht. Bitte exportiere die Datei erneut.');
    let offset = 12, jsonBytes = null, binData = null, chunkIndex = 0;
    while (offset < declaredLength) {
      if (offset + 8 > declaredLength) throw new Error('Ein GLB-Datenblock ist unvollständig.');
      const chunkLength = view.getUint32(offset, true);
      const chunkType = view.getUint32(offset + 4, true);
      const chunkStart = offset + 8, chunkEnd = chunkStart + chunkLength;
      if (chunkEnd > declaredLength || chunkLength % 4 !== 0) throw new Error('Ein GLB-Datenblock hat eine ungültige Länge.');
      if (chunkIndex === 0 && chunkType !== 0x4e4f534a) throw new Error('Der erste GLB-Datenblock muss JSON enthalten.');
      if (chunkType === 0x4e4f534a) {
        if (jsonBytes) throw new Error('Die GLB-Datei enthält mehrere JSON-Datenblöcke.');
        jsonBytes = new Uint8Array(buffer, chunkStart, chunkLength);
      } else if (chunkType === 0x004e4942) {
        if (binData) throw new Error('Die GLB-Datei enthält mehrere BIN-Datenblöcke.');
        binData = new Uint8Array(buffer, chunkStart, chunkLength);
      }
      offset = chunkEnd;
      chunkIndex++;
    }
    if (!jsonBytes) throw new Error('Der JSON-Datenblock fehlt in der GLB-Datei.');
    let gltf;
    try { gltf = JSON.parse(new TextDecoder().decode(jsonBytes).replace(/[\u0000\u0020]+$/g, '')); }
    catch (_) { throw new Error('Der JSON-Datenblock der GLB-Datei ist ungültig.'); }
    return parseGLTFDocument(gltf, binData ? [binData] : []);
  }

  async function parseGLTFZip(buffer) {
    const files = await unzipFiles(buffer);
    const gltfPaths = [...files.keys()].filter(name => /\.gltf$/i.test(name));
    if (!gltfPaths.length) throw new Error('Im ZIP wurde keine .gltf-Datei gefunden. Packe die .gltf-Datei und ihre .bin-Dateien gemeinsam in ein ZIP.');
    if (gltfPaths.length > 1) throw new Error('Im ZIP liegen mehrere .gltf-Dateien. Bitte erstelle ein ZIP mit genau einem Hauptmodell.');
    const gltfPath = gltfPaths[0];
    let gltf;
    try { gltf = JSON.parse(new TextDecoder().decode(files.get(gltfPath))); }
    catch (_) { throw new Error('Die .gltf-Datei enthält kein gültiges JSON.'); }
    return parseGLTFDocument(gltf, [], files, gltfPath);
  }

  function validateMesh(mesh){if(!mesh.vertices.length||!mesh.faces.length)throw new Error('Das Modell enthält keine Dreiecksflächen.');for(const v of mesh.vertices)if(!v||v.length<3||!v.every(Number.isFinite))throw new Error('Das Modell enthält ungültige Koordinaten.');for(const f of mesh.faces)if(f.length!==3||f.some(i=>!Number.isInteger(i)||i<0||i>=mesh.vertices.length))throw new Error('Das Modell enthält ungültige Flächenreferenzen.');}
  function bounds(vertices){const lo=[Infinity,Infinity,Infinity],hi=[-Infinity,-Infinity,-Infinity];for(const v of vertices)for(let k=0;k<3;k++){if(v[k]<lo[k])lo[k]=v[k];if(v[k]>hi[k])hi[k]=v[k];}return {lo,hi,ext:hi.map((x,k)=>x-lo[k])};}
  function meshArea(mesh,f){const a=mesh.vertices[f[0]],b=mesh.vertices[f[1]],c=mesh.vertices[f[2]];return V.len(V.cross(V.sub(b,a),V.sub(c,a)))*.5;}
  function cleanMesh(source,removeIslands){
    const b=bounds(source.vertices);const diagonal=V.len(b.ext);if(!(diagonal>0))throw new Error('Das Modell hat keine räumliche Ausdehnung.');const tol=Math.max(diagonal*1e-7,1e-12);
    const map=new Map(),vertices=[],remap=new Int32Array(source.vertices.length);
    for(let i=0;i<source.vertices.length;i++){const v=source.vertices[i],key=v.map(x=>Math.round(x/tol)).join(',');let id=map.get(key);if(id===undefined){id=vertices.length;vertices.push(v.slice());map.set(key,id);}remap[i]=id;}
    const faces=[],seen=new Set(),areaMin=diagonal*diagonal*1e-12;
    for(const f0 of source.faces){const f=f0.map(i=>remap[i]);if(f[0]===f[1]||f[1]===f[2]||f[0]===f[2])continue;const area=meshArea({vertices},f);if(!Number.isFinite(area)||area<areaMin)continue;const key=f.slice().sort((a,b)=>a-b).join(',');if(seen.has(key))continue;seen.add(key);faces.push(f);}
    if(!faces.length)throw new Error('Nach dem Cleanup sind keine gültigen Flächen übrig.');
    const used=new Set(faces.flat());const compact=[],compactMap=new Map();for(const id of used){compactMap.set(id,compact.length);compact.push(vertices[id]);}let compactFaces=faces.map(f=>f.map(id=>compactMap.get(id)));
    if(removeIslands){const comps=faceComponents(compactFaces,compact.length);if(comps.length>1){comps.sort((a,b)=>b.length-a.length);const keep=new Set();for(const comp of comps){if(comp.length>=Math.max(1,Math.floor(comps[0].length*.005)))for(const fi of comp)keep.add(fi);}const newFaces=compactFaces.filter((_,i)=>keep.has(i));const used2=new Set(newFaces.flat()),verts2=[],map2=new Map();for(const id of used2){map2.set(id,verts2.length);verts2.push(compact[id]);}compactFaces=newFaces.map(f=>f.map(id=>map2.get(id)));const result={vertices:verts2,faces:compactFaces};orientMesh(result);return result;}}
    const result={vertices:compact,faces:compactFaces};orientMesh(result);return result;
  }
  function faceComponents(faces,vertexCount){const byVertex=Array.from({length:vertexCount},()=>[]);for(let i=0;i<faces.length;i++)for(const v of faces[i])byVertex[v].push(i);const visited=new Uint8Array(faces.length),components=[];
    for(let start=0;start<faces.length;start++){if(visited[start])continue;const queue=[start],group=[];visited[start]=1;for(let q=0;q<queue.length;q++){const fi=queue[q];group.push(fi);for(const v of faces[fi])for(const next of byVertex[v])if(!visited[next]){visited[next]=1;queue.push(next);}}components.push(group);}return components;}
  function orientMesh(mesh){
    const edgeMap=new Map();
    for(let fi=0;fi<mesh.faces.length;fi++){const f=mesh.faces[fi];for(const [a,b] of [[f[0],f[1]],[f[1],f[2]],[f[2],f[0]]]){const lo=Math.min(a,b),hi=Math.max(a,b),key=lo+','+hi,dir=a===lo?1:-1;if(!edgeMap.has(key))edgeMap.set(key,[]);edgeMap.get(key).push({face:fi,dir});}}
    const adj=Array.from({length:mesh.faces.length},()=>[]);for(const entries of edgeMap.values()){for(let i=0;i<entries.length;i++)for(let j=i+1;j<entries.length;j++){const a=entries[i],b=entries[j],toggle=a.dir===b.dir?1:0;adj[a.face].push([b.face,toggle]);adj[b.face].push([a.face,toggle]);}}
    const parity=new Int8Array(mesh.faces.length);parity.fill(-1);const groups=[];
    for(let start=0;start<mesh.faces.length;start++){if(parity[start]!==-1)continue;const q=[start],group=[];parity[start]=0;for(let k=0;k<q.length;k++){const fi=q[k];group.push(fi);for(const [other,toggle] of adj[fi]){const expected=parity[fi]^toggle;if(parity[other]===-1){parity[other]=expected;q.push(other);}}}groups.push(group);}
    for(let i=0;i<mesh.faces.length;i++)if(parity[i]===1){const f=mesh.faces[i];[f[1],f[2]]=[f[2],f[1]];}
    // For closed components, use signed volume to make normals point outward.
    for(const group of groups){const set=new Set(group);let closed=true,volume6=0;for(const fi of group){const f=mesh.faces[fi];const a=mesh.vertices[f[0]],b=mesh.vertices[f[1]],c=mesh.vertices[f[2]];volume6+=V.dot(a,V.cross(b,c));for(const [u,v] of [[f[0],f[1]],[f[1],f[2]],[f[2],f[0]]]){const key=Math.min(u,v)+','+Math.max(u,v);if((edgeMap.get(key)||[]).length!==2)closed=false;}}
      if(closed&&volume6<0){for(const fi of group){const f=mesh.faces[fi];[f[1],f[2]]=[f[2],f[1]];}}
    }
  }
  function meshStats(mesh){const edgeCounts=new Map();let area=0,vol6=0;for(const f of mesh.faces){const [a,b,c]=f.map(i=>mesh.vertices[i]);area+=V.len(V.cross(V.sub(b,a),V.sub(c,a)))*.5;vol6+=V.dot(a,V.cross(b,c));for(const [u,v] of [[f[0],f[1]],[f[1],f[2]],[f[2],f[0]]]){const k=u<v?u+','+v:v+','+u;edgeCounts.set(k,(edgeCounts.get(k)||0)+1);}}
    let boundary=0,nonmanifold=0;for(const n of edgeCounts.values()){if(n===1)boundary++;else if(n>2)nonmanifold++;}const b=bounds(mesh.vertices),components=faceComponents(mesh.faces,mesh.vertices.length);return {vertices:mesh.vertices.length,faces:mesh.faces.length,components:components.length,boundary,nonmanifold,watertight:boundary===0&&nonmanifold===0,volume:Math.abs(vol6/6),area,ext:b.ext,ratio:Math.min(...b.ext)/Math.max(...b.ext)};}

  function triangleNormals(mesh){const normals=[],areas=[];for(const f of mesh.faces){const a=mesh.vertices[f[0]],b=mesh.vertices[f[1]],c=mesh.vertices[f[2]],cross=V.cross(V.sub(b,a),V.sub(c,a)),area=V.len(cross)*.5;if(area>1e-14){normals.push(V.mul(cross,1/(2*area)));areas.push(area);}}return {normals,areas};}
  function sixDirections(mesh){const {normals,areas}=triangleNormals(mesh);if(normals.length<6)throw new Error('Zu wenige verwertbare Flächen für sechs Seiten.');const maxA=areas.reduce((m,a)=>Math.max(m,a),0);const centers=[normals[areas.indexOf(maxA)].slice()];
    for(let k=1;k<6;k++){let best=-Infinity,idx=0;for(let i=0;i<normals.length;i++){let sim=-1;for(const c of centers)sim=Math.max(sim,V.dot(normals[i],c));const score=(1-sim)*Math.sqrt(areas[i]/maxA);if(score>best){best=score;idx=i;}}centers.push(normals[idx].slice());}
    let labels=new Int32Array(normals.length);for(let iter=0;iter<50;iter++){let next=new Int32Array(normals.length);for(let i=0;i<normals.length;i++){let best=-Infinity,bi=0;for(let k=0;k<6;k++){const s=V.dot(normals[i],centers[k]);if(s>best){best=s;bi=k;}}next[i]=bi;}
      const sums=Array.from({length:6},()=>[0,0,0]),weights=new Float64Array(6);for(let i=0;i<normals.length;i++){const k=next[i];sums[k]=V.add(sums[k],V.mul(normals[i],areas[i]));weights[k]+=areas[i];}for(let k=0;k<6;k++)if(weights[k]>0)centers[k]=V.norm(sums[k]);labels=next;}
    const clusterAreas=Array.from({length:6},(_,k)=>areas.reduce((s,a,i)=>s+(labels[i]===k?a:0),0));if(clusterAreas.some(a=>a<=1e-12))throw new Error('Keine sechs klar unterscheidbaren dominanten Seiten gefunden.');const order=clusterAreas.map((a,i)=>i).sort((a,b)=>clusterAreas[b]-clusterAreas[a]);const sorted=order.map(i=>centers[i]);
    const spreads=[];for(let i=0;i<normals.length;i++){const dot=Math.max(-1,Math.min(1,V.dot(normals[i],centers[labels[i]])));spreads.push({a:areas[i],d:Math.acos(dot)*180/Math.PI});}const spread=spreads.reduce((s,x)=>s+x.a*x.d,0)/spreads.reduce((s,x)=>s+x.a,0);
    const cv=Math.sqrt(clusterAreas.reduce((s,a)=>s+(a-clusterAreas.reduce((x,y)=>x+y,0)/6)**2,0)/6)/(clusterAreas.reduce((x,y)=>x+y,0)/6);
    const opp=pairOpposite(sorted);return {normals:sorted,areas:order.map(i=>clusterAreas[i]),faceSpread:spread,areaCV:cv,oppositeError:opp.mean,pairs:opp.pairs};}
  function pairOpposite(ns){const pairs=[[0,1],[0,2],[0,3],[0,4],[0,5],[1,2],[1,3],[1,4],[1,5],[2,3],[2,4],[2,5],[3,4],[3,5],[4,5]];let best=null;
    function rec(left,chosen){if(!left.length){const score=chosen.reduce((s,p)=>s+p[2],0);if(!best||score<best.score)best={score,pairs:chosen.slice()};return;}const i=left[0];for(let j=1;j<left.length;j++){const k=left[j],dot=Math.max(-1,Math.min(1,-V.dot(ns[i],ns[k]))),angle=Math.acos(dot)*180/Math.PI;rec(left.filter(x=>x!==i&&x!==k),chosen.concat([[i,k,angle]]));}}
    rec([0,1,2,3,4,5],[]);return {mean:best.pairs.reduce((s,p)=>s+p[2],0)/3,pairs:best.pairs};}
  function diagnostics(mesh){const sides=sixDirections(mesh);const axes=sides.pairs.map(pair=>sides.normals[pair[0]]);const dimensions=axes.map(axis=>{let lo=Infinity,hi=-Infinity;for(const v of mesh.vertices){const d=V.dot(v,axis);if(d<lo)lo=d;if(d>hi)hi=d;}return hi-lo;});const ratio=Math.min(...dimensions)/Math.max(...dimensions);return {...sides,ratio,dimensions};}

  function drawMesh(mesh){const canvas=$('viewer'),ctx=canvas.getContext('2d');const rect=canvas.getBoundingClientRect();const dpr=Math.min(window.devicePixelRatio||1,2);const w=Math.max(1,Math.round(rect.width*dpr)),h=Math.max(1,Math.round(rect.height*dpr));if(canvas.width!==w||canvas.height!==h){canvas.width=w;canvas.height=h;}ctx.clearRect(0,0,w,h);ctx.fillStyle='#1a192a';ctx.fillRect(0,0,w,h);
    if(!mesh){ctx.fillStyle='#aaa5be';ctx.font=`${13*dpr}px -apple-system`;ctx.textAlign='center';ctx.fillText('3D-Modell hier anzeigen',w/2,h/2);return;}
    const bb=bounds(mesh.vertices),center=bb.lo.map((x,i)=>(x+bb.hi[i])/2),scale=1.55/Math.max(...bb.ext);const verts=mesh.vertices.map(v=>V.mul(V.sub(v,center),scale));const maxFaces=16000,stride=Math.max(1,Math.ceil(mesh.faces.length/maxFaces));const q=state.viewQ;const dist=4.2, focal=Math.min(w,h)*.82;const items=[];
    for(let fi=0;fi<mesh.faces.length;fi+=stride){const face=mesh.faces[fi],p=face.map(i=>V.rotate(verts[i],q));const z=p.reduce((s,v)=>s+v[2],0)/3;const normal=V.norm(V.cross(V.sub(p[1],p[0]),V.sub(p[2],p[0])));const light=V.norm([-0.38,0.65,0.85]);const shade=Math.max(.16,Math.min(1,.34+.66*Math.abs(V.dot(normal,light))));const pts=p.map(v=>{const k=focal/(dist-v[2]);return [w/2+v[0]*k,h/2-v[1]*k];});items.push({z,pts,shade,nz:normal[2]});}
    items.sort((a,b)=>a.z-b.z);for(const it of items){ctx.beginPath();ctx.moveTo(it.pts[0][0],it.pts[0][1]);ctx.lineTo(it.pts[1][0],it.pts[1][1]);ctx.lineTo(it.pts[2][0],it.pts[2][1]);ctx.closePath();const c=Math.round(100+it.shade*75);ctx.fillStyle=`rgb(${Math.round(c*.91)},${Math.round(c*.83)},${Math.round(c*1.08)})`;ctx.fill();if(mesh.faces.length<5000){ctx.strokeStyle='rgba(20,18,38,.22)';ctx.lineWidth=.55*dpr;ctx.stroke();}}
    ctx.fillStyle='rgba(255,255,255,.5)';ctx.font=`${9*dpr}px -apple-system`;ctx.textAlign='left';ctx.fillText(`${mesh.faces.length.toLocaleString('de-DE')} Dreiecke`,12*dpr,h-12*dpr);
  }
  V.rotate=(v,q)=>{const [w,x,y,z]=q;const t=[2*(y*v[2]-z*v[1]),2*(z*v[0]-x*v[2]),2*(x*v[1]-y*v[0])];return [v[0]+w*t[0]+(y*t[2]-z*t[1]),v[1]+w*t[1]+(z*t[0]-x*t[2]),v[2]+w*t[2]+(x*t[1]-y*t[0])];};
  function quatMul(a,b){return [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]];}
  function axisAngle(axis,angle){const n=V.norm(axis),s=Math.sin(angle/2);return [Math.cos(angle/2),n[0]*s,n[1]*s,n[2]*s];}
  function normalizeQ(q){const l=Math.hypot(...q)||1;return q.map(x=>x/l);}

  function renderMeshStats(){if(!state.cleanStats)return;const a=state.rawStats,b=state.cleanStats;const rows=[['Vertices',a.vertices,b.vertices],['Dreiecksflächen',a.faces,b.faces],['Komponenten',a.components,b.components],['Offene Randkanten',a.boundary,b.boundary],['Nichtmanifold-Kanten',a.nonmanifold,b.nonmanifold],['Oberflächenfläche',fmt(a.area,3),fmt(b.area,3)]];
    $('meshCompare').innerHTML=`<div class="compare-row header"><span>MESSWERT</span><span>VORHER</span><span>NACHHER</span></div>`+rows.map(r=>`<div class="compare-row"><span class="label">${r[0]}</span><span>${r[1]}</span><span>${r[2]}</span></div>`).join('');
    const ratio=(state.diagnostics?state.diagnostics.ratio:b.ratio)*100;$('meshMetrics').innerHTML=[['Abmessungs-Verhältnis',fmt(ratio,1)+' %','kleinste / größte Ausdehnung'],['Mesh-Komponenten',b.components,'getrennte Teile'],['Randkanten',b.boundary,'offene Kanten'],['Wasserdicht',b.watertight?'Ja':'Nein','geschlossene Oberfläche']].map(m=>`<div class="metric-card"><span>${m[0]}</span><strong>${m[1]}</strong><small>${m[2]}</small></div>`).join('');
    $('geometryTag').textContent=ratio>94&&b.watertight?'Gut geschlossen':'Abweichungen';
  }
  function renderDiagnostics(){const d=state.diagnostics;if(!d)return;const list=[['Kantenverhältnis',fmt(d.ratio*100,1)+' %','100 % = gleich lange Ausdehnungen'],['Ungleichheit der sechs Seitenflächen',fmt(d.areaCV*100,1)+' %','Kleiner ist gleichmäßiger'],['Abweichung gegenüberliegender Flächen',fmt(d.oppositeError,1)+'°','0° = exakt gegenüber'],['Normalen-Streuung innerhalb der Seiten',fmt(d.faceSpread,1)+'°','Kleiner ist planarer']];$('shapeDiagnostics').innerHTML=list.map(x=>`<div class="diagnostic-item"><span>${x[0]}<br><small>${x[2]}</small></span><strong>${x[1]}</strong></div>`).join('');}

  function matMul(a,b){const o=Array(9).fill(0);for(let r=0;r<3;r++)for(let c=0;c<3;c++)for(let k=0;k<3;k++)o[r*3+c]+=a[r*3+k]*b[k*3+c];return o;}
  function matVec(a,v){return [a[0]*v[0]+a[1]*v[1]+a[2]*v[2],a[3]*v[0]+a[4]*v[1]+a[5]*v[2],a[6]*v[0]+a[7]*v[1]+a[8]*v[2]];}
  function transpose(a){return [a[0],a[3],a[6],a[1],a[4],a[7],a[2],a[5],a[8]];}
  function inverse3(m){const [a,b,c,d,e,f,g,h,i]=m,A=e*i-f*h,B=c*h-b*i,C=b*f-c*e,D=f*g-d*i,E=a*i-c*g,F=c*d-a*f,G=d*h-e*g,H=b*g-a*h,I=a*e-b*d,det=a*A+b*D+c*G;if(Math.abs(det)<1e-12)return [6,0,0,0,6,0,0,0,6];return [A,B,C,D,E,F,G,H,I].map(x=>x/det);}
  function rotationMatrix(q){const [w,x,y,z]=q;return [1-2*(y*y+z*z),2*(x*y-z*w),2*(x*z+y*w),2*(x*y+z*w),1-2*(x*x+z*z),2*(y*z-x*w),2*(x*z-y*w),2*(y*z+x*w),1-2*(x*x+y*y)];}
  function inertiaFromMesh(mesh,center,scale,useVolume){const verts=mesh.vertices.map(v=>V.mul(V.sub(v,center),1/scale));let volume=0,first=[0,0,0],second=Array(9).fill(0);
    for(const f of mesh.faces){const a=verts[f[0]],b=verts[f[1]],c=verts[f[2]],vol=V.dot(a,V.cross(b,c))/6;volume+=vol;const sum=V.add(V.add(a,b),c);first=V.add(first,V.mul(sum,vol/4));const list=[a,b,c];for(const v of list)for(let r=0;r<3;r++)for(let col=0;col<3;col++)second[r*3+col]+=vol/20*v[r]*v[col];for(let r=0;r<3;r++)for(let col=0;col<3;col++)second[r*3+col]+=vol/20*sum[r]*sum[col];}
    let com;if(useVolume&&Math.abs(volume)>1e-9){com=V.mul(first,1/volume);const M=second.map((x,idx)=>x/volume-com[Math.floor(idx/3)]*com[idx%3]);const tr=M[0]+M[4]+M[8];const I=[tr-M[0],-M[1],-M[2],-M[3],tr-M[4],-M[5],-M[6],-M[7],tr-M[8]];if(I.every(Number.isFinite)&&Math.abs(inverse3(I)[0])<100)return {center:V.mul(com,scale).map((x,i)=>x+0),inv:inverse3(I)};}
    // Fallback: vertex-cloud covariance, adequate for an approximate solid-body model.
    com=[0,0,0];for(const v of verts)com=V.add(com,v);com=V.mul(com,1/verts.length);let cov=Array(9).fill(0);for(const v0 of verts){const v=V.sub(v0,com);for(let r=0;r<3;r++)for(let c=0;c<3;c++)cov[r*3+c]+=v[r]*v[c]/verts.length;}const tr=cov[0]+cov[4]+cov[8],I=[tr-cov[0],-cov[1],-cov[2],-cov[3],tr-cov[4],-cov[5],-cov[6],-cov[7],tr-cov[8]];return {center:V.mul(com,scale),inv:inverse3(I)};
  }
  function randomGenerator(seed){let a=seed>>>0;return ()=>{a+=0x6D2B79F5;let t=a;t=Math.imul(t^(t>>>15),t|1);t^=t+Math.imul(t^(t>>>7),t|61);return ((t^(t>>>14))>>>0)/4294967296;};}
  function randomQuaternion(rng){const u1=rng(),u2=rng(),u3=rng();const x=Math.sqrt(1-u1)*Math.sin(2*Math.PI*u2),y=Math.sqrt(1-u1)*Math.cos(2*Math.PI*u2),z=Math.sqrt(u1)*Math.sin(2*Math.PI*u3),w=Math.sqrt(u1)*Math.cos(2*Math.PI*u3);return [w,x,y,z];}
  function applyImpulse(body,r,impulse,IinvWorld){body.v=V.add(body.v,impulse);body.w=V.add(body.w,matVec(IinvWorld,V.cross(r,impulse)));}
  function contactResolve(body,localPoints,IinvLocal){const R=rotationMatrix(body.q),IinvWorld=matMul(matMul(R,IinvLocal),transpose(R));let minZ=Infinity;
    for(const lp of localPoints){const r=V.rotate(lp,body.q),point=V.add(body.p,r);if(point[2]<minZ)minZ=point[2];if(point[2]>=0)continue;const vel=V.add(body.v,V.cross(body.w,r));const vn=vel[2];if(vn<0){const rn=V.cross(r,[0,0,1]);const denom=1+V.cross(matVec(IinvWorld,rn),r)[2];const j=-(1.04*vn)/Math.max(denom,.08);const impulse=[0,0,j];applyImpulse(body,r,impulse,IinvWorld);
        const v2=V.add(body.v,V.cross(body.w,r)),t=[v2[0],v2[1],0],tl=V.len(t);if(tl>1e-7){const dir=V.mul(t,1/tl),rt=V.cross(r,dir),denT=1+V.dot(dir,V.cross(matVec(IinvWorld,rt),r));let jt=-tl/Math.max(denT,.08);jt=Math.max(-.58*j,Math.min(.58*j,jt));applyImpulse(body,r,V.mul(dir,jt),IinvWorld);}}
    }
    if(minZ<0)body.p[2]+=-minZ*.78;return minZ<0;
  }
  function simulateTrial(mesh,sideNormals,rng,localPoints,invI){const q=randomQuaternion(rng);const body={q:normalizeQ(q),p:[0,0,1.35],v:[(rng()-.5)*.8,(rng()-.5)*.8,.25+rng()*.75],w:[0,0,0]};let axis=V.norm([rng()-.5,rng()-.5,rng()-.5]);body.w=V.mul(axis,4+rng()*6);let calm=0,settled=false;const dt=1/120;
    for(let step=0;step<720;step++){body.v[2]-=9.81*dt;body.p=V.add(body.p,V.mul(body.v,dt));const speed=V.len(body.w),angle=speed*dt;if(angle>1e-10)body.q=normalizeQ(quatMul(axisAngle(body.w,angle),body.q));const touching=contactResolve(body,localPoints,invI);body.v=V.mul(body.v,.9994);body.w=V.mul(body.w,.9975);if(touching){body.v[0]*=.985;body.v[1]*=.985;body.w=V.mul(body.w,.99);}
      if(step>80&&V.len(body.v)<.06&&V.len(body.w)<.08){calm++;if(calm>38){settled=true;break;}}else calm=0;
    }
    const top=sideNormals.map(n=>V.rotate(n,body.q)[2]);let idx=0;for(let i=1;i<6;i++)if(top[i]>top[idx])idx=i;return {idx,settled};
  }
  function pointSubset(vertices,max=110){if(vertices.length<=max)return vertices;const step=Math.ceil(vertices.length/1400),candidates=[];for(let i=0;i<vertices.length;i+=step)candidates.push(vertices[i]);const out=[candidates[0]],picked=new Set([0]);while(out.length<Math.min(max,candidates.length)){let best=-1,bestD=-1;for(let i=0;i<candidates.length;i++){if(picked.has(i))continue;let md=Infinity;for(const p of out){const d=V.len(V.sub(candidates[i],p));if(d<md)md=d;}if(md>bestD){bestD=md;best=i;}}if(best<0)break;picked.add(best);out.push(candidates[best]);}return out;}
  function fairnessScore(counts){const n=counts.reduce((a,b)=>a+b,0);if(!n)return 0;const tv=.5*counts.reduce((s,c)=>s+Math.abs(c/n-1/6),0);return Math.max(0,Math.min(100,100*(1-tv/(5/6))));}
  function percentile(values,p){const a=values.slice().sort((x,y)=>x-y),pos=(a.length-1)*p,lo=Math.floor(pos),hi=Math.ceil(pos);return a[lo]+(a[hi]-a[lo])*(pos-lo);}
  async function runSimulation(){if(!state.clean||!state.diagnostics)return;const trials=+$('trialCount').value;const seed=42621;const rng=randomGenerator(seed);const mesh=state.clean;const bb=bounds(mesh.vertices);const scale=Math.max(...bb.ext);const vertexMean=mesh.vertices.reduce((s,v)=>V.add(s,v),[0,0,0]).map(x=>x/mesh.vertices.length);const inertia=inertiaFromMesh(mesh,vertexMean,scale,state.cleanStats.watertight);const bodyCenter=V.add(vertexMean,inertia.center);const verts=mesh.vertices.map(v=>V.mul(V.sub(v,bodyCenter),1/scale));
    const localPoints=pointSubset(verts,100);const invI=inertia.inv;const counts=[0,0,0,0,0,0];let timeouts=0;const progress=$('simulationProgress');progress.classList.remove('hidden');$('results').classList.add('hidden');$('simulateButton').disabled=true;
    for(let i=0;i<trials;i++){const result=simulateTrial(mesh,state.diagnostics.normals,rng,localPoints,invI);counts[result.idx]++;if(!result.settled)timeouts++;if((i+1)%Math.max(1,Math.floor(trials/35))===0||i===trials-1){const p=(i+1)/trials*100;$('progressFill').style.width=p+'%';$('progressCaption').textContent=`Wurf ${i+1} von ${trials} · ${Math.round(p)} %`;await new Promise(r=>setTimeout(r,0));}}
    const score=fairnessScore(counts),probs=counts.map(c=>c/trials);const bootRng=randomGenerator(seed+81),boot=[];for(let b=0;b<300;b++){const sample=Array(6).fill(0);for(let j=0;j<trials;j++){const r=bootRng();let sum=0;for(let k=0;k<6;k++){sum+=probs[k];if(r<=sum||k===5){sample[k]++;break;}}}boot.push(fairnessScore(sample));}
    state.simulation={counts,probs,score,low:percentile(boot,.025),high:percentile(boot,.975),timeouts,trials};renderResults();$('results').classList.remove('hidden');$('simulationStatus').textContent=`Abgeschlossen: ${trials} simulierte Würfe.`;$('simulateButton').disabled=false;progress.classList.add('hidden');toast('Fairness-Simulation abgeschlossen.');
  }
  function renderResults(){const r=state.simulation;$('scoreValue').textContent=fmt(r.score,1);$('scoreRingValue').textContent=Math.round(r.score)+'%';$('scoreRing').style.setProperty('--score',r.score+'%');$('scoreDescription').textContent=r.score>97?'Die beobachteten Ergebnisse liegen sehr nahe an einer Gleichverteilung.':r.score>85?'Die Verteilung zeigt eine moderate Abweichung vom Ideal.':'Die Simulation zeigt eine deutliche Bevorzugung bestimmter Seiten.';$('scoreInterval').textContent=`${fmt(r.low,1)}–${fmt(r.high,1)} %`;
    $('resultRows').innerHTML=r.counts.map((c,i)=>`<div class="result-row"><span class="side">Seite ${i+1}</span><div class="bar-track"><div class="bar-fill" style="width:${r.probs[i]*100}%"></div></div><strong>${fmt(r.probs[i]*100,1)}%</strong></div>`).join('');drawResultsChart(r.probs);$('simulationCaveat').textContent=`${r.timeouts} von ${r.trials} Würfen erreichten das Zeitlimit ohne die Ruhebedingung. Die Simulation nutzt einen vereinfachten Starrkörper-Ansatz, eine approximierte Massenverteilung und eine starre, ebene Unterlage.`;}
  function drawResultsChart(probs){const c=$('resultsChart'),ctx=c.getContext('2d'),rect=c.getBoundingClientRect(),dpr=Math.min(devicePixelRatio||1,2),w=Math.max(1,Math.round(rect.width*dpr)),h=Math.max(1,Math.round(rect.height*dpr));c.width=w;c.height=h;ctx.clearRect(0,0,w,h);const pad={l:28*dpr,r:8*dpr,t:12*dpr,b:28*dpr},cw=w-pad.l-pad.r,ch=h-pad.t-pad.b;ctx.font=`${9*dpr}px -apple-system`;ctx.textAlign='right';ctx.textBaseline='middle';for(let i=0;i<=4;i++){const val=i*25,y=pad.t+ch*(1-i/4);ctx.strokeStyle='rgba(255,255,255,.09)';ctx.beginPath();ctx.moveTo(pad.l,y);ctx.lineTo(w-pad.r,y);ctx.stroke();ctx.fillStyle='#827e96';ctx.fillText(val+'%',pad.l-6*dpr,y);}const ideal=ch*(1-100/6/100);ctx.setLineDash([4*dpr,4*dpr]);ctx.strokeStyle='#75e3c2';ctx.lineWidth=1.5*dpr;ctx.beginPath();ctx.moveTo(pad.l,pad.t+ideal);ctx.lineTo(w-pad.r,pad.t+ideal);ctx.stroke();ctx.setLineDash([]);const slot=cw/6,bw=slot*.52;probs.forEach((v,i)=>{const bh=ch*v;const x=pad.l+slot*i+(slot-bw)/2,y=pad.t+ch-bh;const grad=ctx.createLinearGradient(0,y,0,pad.t+ch);grad.addColorStop(0,'#b7aaff');grad.addColorStop(1,'#715cda');ctx.fillStyle=grad;ctx.beginPath();ctx.roundRect(x,y,bw,bh,4*dpr);ctx.fill();ctx.fillStyle='#a5a0b7';ctx.textAlign='center';ctx.fillText(String(i+1),x+bw/2,h-10*dpr);});}

  async function loadFile(file){try{const ext=file.name.split('.').pop().toLowerCase();if(!['stl','obj','ply','zip','glb'].includes(ext))throw new Error('Dieses Format wird nicht unterstützt. Nutze STL, OBJ, PLY, GLB oder ein ZIP mit einer GLTF-2.0-Datei.');$('cleanStatus').textContent=ext==='zip'?'GLTF-ZIP wird entpackt und gelesen …':ext==='glb'?'GLB-Modell wird gelesen …':'Datei wird gelesen …';const buffer=await file.arrayBuffer();let mesh=ext==='zip'?await parseGLTFZip(buffer):ext==='glb'?parseGLB(buffer):ext==='stl'?parseSTL(buffer):ext==='obj'?parseOBJ(buffer):parsePLY(buffer);validateMesh(mesh);state.raw=mesh;state.fileName=file.name;state.clean=null;state.rawStats=meshStats(mesh);state.cleanStats=null;state.diagnostics=null;state.simulation=null;$('fileName').textContent=file.name;$('fileMeta').textContent=`${mesh.vertices.length.toLocaleString('de-DE')} Punkte · ${mesh.faces.length.toLocaleString('de-DE')} Dreiecke · ${ext==='zip'?'GLTF 2.0 (ZIP)':ext==='glb'?'GLB / glTF 2.0':ext.toUpperCase()}`;$('cleanButton').disabled=false;$('simulateButton').disabled=true;$('exportButton').disabled=true;$('cleanStatus').textContent='Modell geladen. Du kannst jetzt das Mesh bereinigen.';$('simulationStatus').textContent='Bereinige zuerst dein Modell.';$('meshView').value='raw';$('meshView').options[1].disabled=true;$('viewerLabel').textContent='Originalmodell';$('appContent').classList.remove('hidden');$('uploadPanel').classList.add('hidden');$('results').classList.add('hidden');$('shapeDiagnostics').innerHTML='<div class="empty-state">Nach dem Cleanup werden die sechs dominanten Seiten untersucht.</div>';$('meshMetrics').innerHTML=['Abmessungs-Verhältnis','Mesh-Komponenten','Randkanten','Wasserdicht'].map(x=>`<div class="metric-card"><span>${x}</span><strong>—</strong><small>Wird analysiert</small></div>`).join('');renderMesh(mesh);switchTab('model');toast('3D-Modell wurde lokal geladen.');}catch(e){$('cleanStatus').textContent=e.message;toast(e.message);}}
  function renderMesh(mesh){drawMesh(mesh);}
  function switchTab(name){document.querySelectorAll('.tab').forEach(t=>t.classList.toggle('active',t.dataset.tab===name));document.querySelectorAll('.tab-page').forEach(p=>p.classList.toggle('active',p.id==='page-'+name));if(name==='model')setTimeout(()=>renderMesh(state.clean&&$('meshView').value==='clean'?state.clean:state.raw),30);if(name==='simulation'&&state.simulation)drawResultsChart(state.simulation.probs);}

  $('fileInput').addEventListener('change',e=>{const file=e.target.files&&e.target.files[0];if(file)loadFile(file);e.target.value='';});$('newFileButton').addEventListener('click',()=>$('fileInput').click());
  $('cleanButton').addEventListener('click',()=>{if(!state.raw)return;try{$('cleanButton').disabled=true;$('cleanStatus').textContent='Bereinige Punkte und Flächen …';setTimeout(()=>{try{state.clean=cleanMesh(state.raw,$('removeIslands').checked);state.cleanStats=meshStats(state.clean);state.diagnostics=diagnostics(state.clean);state.simulation=null;renderMeshStats();renderDiagnostics();$('meshView').options[1].disabled=false;$('meshView').value='clean';$('viewerLabel').textContent='Bereinigtes Modell';$('exportButton').disabled=false;$('simulateButton').disabled=false;$('cleanStatus').textContent=`Bereinigung abgeschlossen · ${state.rawStats.vertices-state.cleanStats.vertices} doppelte/ungenutzte Punkte und ${state.rawStats.faces-state.cleanStats.faces} Flächen entfernt.`;$('simulationStatus').textContent='Modell bereit. Starte die Fairness-Simulation.';renderMesh(state.clean);switchTab('analysis');toast('Mesh erfolgreich bereinigt.');}catch(e){$('cleanStatus').textContent='Fehler: '+e.message;toast('Cleanup fehlgeschlagen: '+e.message);}finally{$('cleanButton').disabled=false;}},30);}catch(e){$('cleanStatus').textContent=e.message;$('cleanButton').disabled=false;}});
  document.querySelectorAll('.tab').forEach(t=>t.addEventListener('click',()=>switchTab(t.dataset.tab)));$('meshView').addEventListener('change',()=>{const clean=$('meshView').value==='clean'&&state.clean;renderMesh(clean?state.clean:state.raw);$('viewerLabel').textContent=clean?'Bereinigtes Modell':'Originalmodell';});$('resetView').addEventListener('click',()=>{state.viewQ=[0.91,-.22,.18,.28];renderMesh(state.clean&&$('meshView').value==='clean'?state.clean:state.raw);});
  $('trialCount').addEventListener('input',()=>{$('trialValue').textContent=$('trialCount').value;});$('simulateButton').addEventListener('click',()=>runSimulation().catch(e=>{console.error(e);$('simulationStatus').textContent='Fehler in der Simulation: '+e.message;$('simulateButton').disabled=false;$('simulationProgress').classList.add('hidden');toast('Simulation fehlgeschlagen.');}));
  async function exportSTL(){const mesh=state.clean;if(!mesh)return;let out='solid DiceLab\n';for(const f of mesh.faces){const a=mesh.vertices[f[0]],b=mesh.vertices[f[1]],c=mesh.vertices[f[2]],n=V.norm(V.cross(V.sub(b,a),V.sub(c,a)));out+=` facet normal ${n.join(' ')}\n  outer loop\n`;for(const v of [a,b,c])out+=`   vertex ${v.join(' ')}\n`;out+='  endloop\n endfacet\n';}out+='endsolid DiceLab\n';const blob=new Blob([out],{type:'model/stl'});const filename=(state.fileName||'wuerfel').replace(/\.[^.]+$/,'')+'_cleaned.stl';const file=new File([blob],filename,{type:'model/stl'});if(navigator.canShare&&navigator.canShare({files:[file]})){try{await navigator.share({files:[file],title:'Bereinigtes Würfelmodell'});return;}catch(err){if(err.name==='AbortError')return;}}
    const url=URL.createObjectURL(blob),a=document.createElement('a');a.href=url;a.download=filename;document.body.appendChild(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),4000);toast('STL-Export wurde vorbereitet.');}
  $('exportButton').addEventListener('click',exportSTL);

  const canvas=$('viewer');canvas.addEventListener('pointerdown',e=>{canvas.setPointerCapture(e.pointerId);state.drag={x:e.clientX,y:e.clientY};});canvas.addEventListener('pointermove',e=>{if(!state.drag)return;const dx=e.clientX-state.drag.x,dy=e.clientY-state.drag.y;state.drag={x:e.clientX,y:e.clientY};const yaw=axisAngle([0,1,0],dx*.009),pitch=axisAngle([1,0,0],dy*.009);state.viewQ=normalizeQ(quatMul(yaw,quatMul(pitch,state.viewQ)));renderMesh(state.clean&&$('meshView').value==='clean'?state.clean:state.raw);});const stopDrag=()=>state.drag=null;canvas.addEventListener('pointerup',stopDrag);canvas.addEventListener('pointercancel',stopDrag);
  window.addEventListener('resize',()=>{if(state.raw)renderMesh(state.clean&&$('meshView').value==='clean'?state.clean:state.raw);if(state.simulation)drawResultsChart(state.simulation.probs);});
  if('serviceWorker' in navigator&&location.protocol.startsWith('http'))window.addEventListener('load',()=>navigator.serviceWorker.register('./sw.js').catch(()=>{}));
  renderMesh(null);
})();
