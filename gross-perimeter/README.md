# A quantile interpolation proof of finite conformal perimeter for the Gross embedding

BBmmo-code (human) and GPT (AI, via OpenAI Codex). [PDF](GrossPerimeter.pdf) · [LaTeX source](GrossPerimeter.tex) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

This is an alternative proof of the finiteness question in [Maher Boudabra, Section 7](https://arxiv.org/html/2611.23461v1#S7). The [earlier Lean proof by asieke](https://github.com/lefttosolve2/open-math-agents/pull/349946) already establishes finiteness. Its [intermediate estimates](https://github.com/lefttosolve2/open-math-agents/blob/02d1fd1f046e93cba050225d070c60bda1970f1c/proofs/arxiv-2611.23461.lean#L3716-L3746) also imply an absolute-factor comparison. See Section 1 of the paper for the derivation and exact source lines.

Here we transfer large-set Lipschitz control to quantile ranks and interpolate across complementary arcs of nested sets. The derivative of each successive difference has integral zero on every such arc. Sections 3–5 use this cancellation to derive an explicit, unoptimized factor of 600,000.

BBmmo-code selected the problem and directed the research. GPT developed the argument, wrote the manuscript and carried out internal checks. This preprint makes no priority claim and has no external peer review or formal verification of its own.

To typeset the paper run `tectonic GrossPerimeter.tex` in this folder. All estimates are derived in the text. No numerical experiment or external proof file is needed.
