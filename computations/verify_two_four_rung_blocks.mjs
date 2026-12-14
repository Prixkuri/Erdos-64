// Two OPEN n-point paths with a perfect matching. Check every permutation
// by extending its prefix and rejecting each new two- or four-rung dyadic cycle.
function power(length) {
  return (length & (length - 1)) === 0;
}

function verify(n) {
  const image = [], used = new Uint8Array(n);
  let states = 0;
  function closes(i, y) {
    for (let j = 0; j < i; j++) {
      if (power(i - j + Math.abs(y - image[j]) + 2)) return true;
    }
    for (let c = 2; c < i; c++) {
      const lo = Math.min(image[c], y), hi = Math.max(image[c], y);
      for (let b = 1; b < c; b++) {
        for (let a = 0; a < b; a++) {
          const left = Math.min(image[a], image[b]);
          const right = Math.max(image[a], image[b]);
          if (right < lo || hi < left) continue;
          const blue = Math.abs(left - lo) + Math.abs(right - hi);
          if (power(b - a + i - c + blue + 4)) return true;
        }
      }
    }
    return false;
  }
  function extend(i) {
    states++;
    if (i === n) return true;
    for (let y = 0; y < n; y++) {
      if (used[y] || closes(i, y)) continue;
      image.push(y);
      used[y] = 1;
      if (extend(i + 1)) return true;
      image.pop();
      used[y] = 0;
    }
    return false;
  }
  const survives = extend(0);
  return {n, states, survivor: survives ? image : null};
}

for (let n = 2; n <= 20; n++) {
  const result = verify(n);
  console.log(JSON.stringify(result));
  if (result.survivor) {
    process.exitCode = 1;
    break;
  }
}
