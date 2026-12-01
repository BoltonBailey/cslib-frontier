// Domain Maps Hub (`maps/index.html`): overview KPIs and entry cards into every domain map.
"use strict";

(() => {
  M.header("Overview");
  const d = M.data;

  M.tiles(document.getElementById("tiles"), [
    ["Formalized problems", d.reductions.problems, `${M.int(d.reductions.edges)} reduction edges`],
    ["enc_structure layouts", d.reductions.encodings, "Inspectable binary records"],
    ["Crypto assumptions", d.crypto.assumptions, `${d.crypto.standard} std · ${d.crypto.novel} novel · ${d.crypto.vocabulary} vocab`],
    ["Algorithm packages", d.algorithms.packages, `${M.int(d.algorithms.modules)} modules · ${d.algorithms.clis} CLIs`],
    ["Computation models", d.models.models, `${d.models.bridges} verified bridges`],
    ["Roadmap directions", d.blueprints.directions, `${d.blueprints.landmarks} priority landmarks`],
    ["Textbook errata caught", d.errata.total, `${d.errata.corrected} corrected in Lean`],
  ]);

  const cards = [
    {
      href: "../class-inclusions/",
      title: "Complexity Zoo",
      color: "var(--s7)",
      desc: "Interactive inclusion and strict-separation matrices with coupled SVG Hasse diagrams, shortest theorem derivation chains, uniform/circuit/TFNP grids, algebraic VP ⊊ VNP, and fine-grained ¬ETH.",
      pills: ["4 grids", "Coupled Hasse DAG", "Proof & literature chains", "Open target filter"],
    },
    {
      href: "reductions.html",
      title: "Problem Reductions & Encodings",
      color: "var(--s2)",
      desc: "BFS shortest-path finder across formalized many-one, logspace, parsimonious, metric and Levin reductions, paired with an enc_structure binary layout inspector and Guide links.",
      pills: [
        `${M.int(d.reductions.problems)} problems`,
        `${M.int(d.reductions.edges)} reductions`,
        `${M.int(d.reductions.encodings)} enc_structure types`,
      ],
    },
    {
      href: "crypto.html",
      title: "Cryptographic Assumptions & Security",
      color: "var(--s1)",
      desc: `All CI-checked hardness assumptions across ${d.crypto.sections} inventory sections, linked to security theorems, non-vacuity tests, flagship schemes (ML-KEM, ML-DSA, SLH-DSA, HQC, FHE, Garbling, UC), and advisory baselines.`,
      pills: [
        `${M.int(d.crypto.assumptions)} assumptions`,
        `${M.int(d.crypto.withNonvacuity)} non-vacuity tests`,
        `${M.int(d.crypto.securityTheorems)} security theorems`,
      ],
    },
    {
      href: "algorithms.html",
      title: "Algorithms & Data Structures Atlas",
      color: "var(--s3)",
      desc: "Algorithms, data structures, streaming sketches, property testers, and distributed protocols organized by machine model (Certified Word RAM, Executable Lean, FreeM Query, Streaming, Distributed), cited papers, and compiled CLIs.",
      pills: [
        `${M.int(d.algorithms.packages)} packages`,
        `${M.int(d.algorithms.wordRamPackages)} Word RAM`,
        `${M.int(d.algorithms.papers)} cited papers`,
        `${d.algorithms.clis} CLIs`,
      ],
    },
    {
      href: "models.html",
      title: "Live Computation-Model Map",
      color: "var(--s4)",
      desc: "Live successor to the frozen manual model map: multi-tape/single-tape/oracle TMs, Word RAM, Boolean & arithmetic circuits, branching programs, FO(LFP)/FO(TC), ProbComp, query/cell-probe, communication, quantum, and SQL.",
      pills: [
        `${d.models.models} model families`,
        `${d.models.bridges} verified bridges`,
        `${M.int(d.models.modulesCovered)} modules`,
      ],
    },
    {
      href: "blueprints.html",
      title: "Live Landmark Blueprints",
      color: "var(--s5)",
      desc: `Priority landmark queue, optional mega-projects, ${d.blueprints.programs} active programs, and per-area roadmap directions cross-referenced with live module and theorem counts already landed in CslibFrontier.`,
      pills: [
        `${d.blueprints.landmarks} priority landmarks`,
        `${d.blueprints.programs} programs`,
        `${M.int(d.blueprints.distinctIssues)} linked issues`,
      ],
    },
    {
      href: "errata.html",
      title: "Textbook Errata Caught in Lean",
      color: "var(--s8)",
      desc: `Educational catalogue of false printed corollaries, flipped signs, impossible constants, and missing hypotheses uncovered across the ${d.errata.books} source-pinned textbook and paper audits under results/.`,
      pills: [
        `${M.int(d.errata.total)} source defects`,
        `${M.int(d.errata.corrected)} corrected & proved`,
        `${M.int(d.errata.counterexamples)} with test witnesses`,
      ],
    },
  ];

  document.getElementById("hub-cards").innerHTML = cards.map((c) =>
    `<a class="card hub-card" href="${M.esc(c.href)}">` +
    `<h3><span><span class="key" style="background:${c.color};margin-right:7px"></span>${M.esc(c.title)}</span>` +
    `<span class="muted" aria-hidden="true">→</span></h3>` +
    `<p>${M.esc(c.desc)}</p>` +
    `<div class="hub-metrics">${c.pills.map((p) => M.pill(p)).join("")}</div></a>`
  ).join("");
})();
