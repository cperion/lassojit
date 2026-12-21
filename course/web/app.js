// LassoJIT Interactive Course — Router, State, Source Peek & Animation Lifecycle
(function () {
  const CHAPTERS = [
    ...(window.COURSE_CHAPTERS_1_5 || []),
    ...(window.COURSE_CHAPTERS_6_10 || [])
  ];

  const STORAGE_DONE = "lassojit_course_done_v1";
  const STORAGE_THEME = "lassojit_course_theme_v1";

  let currentIdx = 0;
  let activeWidgets = [];
  let completed = new Set(JSON.parse(localStorage.getItem(STORAGE_DONE) || "[]"));

  const navEl = document.getElementById("chapter-nav");
  const contentEl = document.getElementById("chapter-content");
  const footerEl = document.getElementById("chapter-footer");
  const crumbEl = document.getElementById("breadcrumb");
  const progLabel = document.getElementById("progress-label");
  const progFill = document.getElementById("progress-fill");
  const btnPrev = document.getElementById("btn-prev");
  const btnNext = document.getElementById("btn-next");
  const btnDone = document.getElementById("btn-mark-complete");
  const sidebar = document.getElementById("sidebar");

  // Theme initialization
  const savedTheme = localStorage.getItem(STORAGE_THEME) || "dark";
  document.documentElement.setAttribute("data-theme", savedTheme);
  document.getElementById("theme-toggle").onclick = () => {
    const next = document.documentElement.getAttribute("data-theme") === "dark" ? "light" : "dark";
    document.documentElement.setAttribute("data-theme", next);
    localStorage.setItem(STORAGE_THEME, next);
  };

  document.getElementById("menu-toggle").onclick = () => sidebar.classList.toggle("open");

  function saveProgress() {
    localStorage.setItem(STORAGE_DONE, JSON.stringify([...completed]));
    const pct = Math.round((completed.size / CHAPTERS.length) * 100);
    progLabel.textContent = `${completed.size} / ${CHAPTERS.length}`;
    progFill.style.width = `${pct}%`;
  }

  function renderNav() {
    navEl.innerHTML = CHAPTERS.map((ch, i) => {
      const isDone = completed.has(ch.id);
      const isActive = i === currentIdx;
      return `
        <button class="nav-item ${isActive ? "active" : ""} ${isDone ? "done" : ""}" data-idx="${i}">
          <span class="nav-num">${isDone ? "✓" : ch.num}</span>
          <span class="nav-text">
            <div class="nav-title">${ch.title}</div>
            <div class="nav-sub">${ch.short}</div>
          </span>
        </button>
      `;
    }).join("");

    navEl.querySelectorAll(".nav-item").forEach(btn => {
      btn.onclick = () => {
        sidebar.classList.remove("open");
        goTo(Number(btn.dataset.idx));
      };
    });
  }

  // Live Source Modal (talks to /api/source/<file> on course/server.lua)
  const modal = document.getElementById("source-modal");
  const modalFile = document.getElementById("modal-filename");
  const modalMeta = document.getElementById("modal-meta");
  const modalCode = document.getElementById("modal-code");
  document.getElementById("modal-close").onclick = () => { modal.hidden = true; };
  modal.onclick = (e) => { if (e.target === modal) modal.hidden = true; };

  async function openSourceFile(filename) {
    modalFile.textContent = filename;
    modalMeta.textContent = "Loading from Lua server...";
    modalCode.textContent = "";
    modal.hidden = false;
    try {
      const res = await fetch("/api/source/" + encodeURIComponent(filename));
      const data = await res.json();
      if (!res.ok) throw new Error(data.error || "Failed to load");
      modalMeta.textContent = `${data.lines} lines · ${data.bytes.toLocaleString()} bytes${data.truncated ? " (first 12 KB shown)" : ""}`;
      modalCode.textContent = data.content;
    } catch (err) {
      modalMeta.textContent = "Error";
      modalCode.textContent = "Could not fetch source file: " + err.message;
    }
  }

  function mountAnimations() {
    activeWidgets.forEach(w => { if (w && w.destroy) w.destroy(); });
    activeWidgets = [];
    contentEl.querySelectorAll(".anim-mount").forEach(mount => {
      const key = mount.dataset.anim;
      const fn = window.COURSE_ANIMATIONS && window.COURSE_ANIMATIONS[key];
      if (fn) {
        const w = fn(mount);
        mount._widgetRef = w;
        activeWidgets.push(w);
      }
    });
  }

  function wireFilePills() {
    contentEl.querySelectorAll(".file-pills[data-files]").forEach(wrap => {
      const files = wrap.dataset.files.split(",").map(s => s.trim()).filter(Boolean);
      wrap.innerHTML = files.map(f => `<button class="file-pill" data-src="${f}">📄 ${f}</button>`).join("");
      wrap.querySelectorAll("[data-src]").forEach(btn => {
        btn.onclick = () => openSourceFile(btn.dataset.src);
      });
    });
  }

  function renderChapter() {
    const ch = CHAPTERS[currentIdx];
    crumbEl.textContent = `Chapter ${ch.num} / ${CHAPTERS.length} — ${ch.title}`;
    contentEl.innerHTML = ch.html;

    const isDone = completed.has(ch.id);
    btnDone.textContent = isDone ? "✓ Completed" : "Mark Complete";
    btnDone.classList.toggle("completed", isDone);
    btnPrev.disabled = currentIdx === 0;
    btnNext.disabled = currentIdx === CHAPTERS.length - 1;

    const prevCh = CHAPTERS[currentIdx - 1];
    const nextCh = CHAPTERS[currentIdx + 1];
    footerEl.innerHTML = `
      ${prevCh ? `<button class="footer-nav-card" data-go="${currentIdx - 1}"><div class="footer-nav-dir">← Previous</div><div class="footer-nav-title">${prevCh.num}. ${prevCh.title}</div></button>` : `<div></div>`}
      ${nextCh ? `<button class="footer-nav-card right" data-go="${currentIdx + 1}"><div class="footer-nav-dir">Next Chapter →</div><div class="footer-nav-title">${nextCh.num}. ${nextCh.title}</div></button>` : `<div></div>`}
    `;
    footerEl.querySelectorAll("[data-go]").forEach(b => {
      b.onclick = () => goTo(Number(b.dataset.go));
    });

    wireFilePills();
    mountAnimations();
    renderNav();
    saveProgress();
    window.scrollTo({ top: 0, behavior: "smooth" });
  }

  function goTo(idx) {
    currentIdx = Math.max(0, Math.min(CHAPTERS.length - 1, idx));
    history.replaceState(null, "", "#" + CHAPTERS[currentIdx].id);
    renderChapter();
  }

  btnPrev.onclick = () => goTo(currentIdx - 1);
  btnNext.onclick = () => goTo(currentIdx + 1);
  btnDone.onclick = () => {
    const id = CHAPTERS[currentIdx].id;
    if (completed.has(id)) completed.delete(id);
    else completed.add(id);
    renderChapter();
  };

  window.addEventListener("keydown", (e) => {
    if (!modal.hidden && e.key === "Escape") { modal.hidden = true; return; }
    if (e.target.tagName === "INPUT" || e.target.tagName === "TEXTAREA") return;
    if (e.key === "ArrowRight") goTo(currentIdx + 1);
    else if (e.key === "ArrowLeft") goTo(currentIdx - 1);
  });

  // Initial route from hash
  const hash = location.hash.replace("#", "");
  const found = CHAPTERS.findIndex(c => c.id === hash);
  currentIdx = found >= 0 ? found : 0;
  renderChapter();
})();
