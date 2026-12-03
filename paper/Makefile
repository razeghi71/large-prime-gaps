# Builds paper.pdf with tectonic (https://tectonic-typesetting.github.io); it downloads the
# LaTeX packages it needs on first use.
paper.pdf: paper.tex
	tectonic paper.tex

clean:
	rm -f paper.aux paper.log paper.out paper.toc

.PHONY: clean
