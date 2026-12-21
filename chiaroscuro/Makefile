# AsciiDoc documentation pipeline.
#
# DOCS.adoc and todos.adoc are the root project documents. Work-in-progress
# PRDs live under docs/prd/. Literature reviews live under docs/lit-review/.
# Module design notes join the source set as crates/*/src/**/mod.adoc files when
# their boundaries settle. Rendered HTML is a build artifact under build/docs/.
#
# Toolchain: Asciidoctor is pinned in ./Gemfile and installed project-locally
# with `bundle install` (into ./vendor/bundle).

SHELL := /bin/bash
RUBY := bundle exec ruby
# Resolve the executable through the locked gem; no global binstub is required.
ASCIIDOCTOR := $(RUBY) -e 'load Gem.bin_path(%q{asciidoctor}, %q{asciidoctor})' --
PRD_DOCS := $(shell find docs/prd -type f -name '*.adoc' | LC_ALL=C sort)
LIT_REVIEW_DOCS := $(shell find docs/lit-review -type f -name '*.adoc' | LC_ALL=C sort)
MODULE_DOCS := $(shell find crates -type f -path '*/src/*' -name 'mod.adoc' | LC_ALL=C sort)
DOC_SOURCES := DOCS.adoc todos.adoc $(PRD_DOCS) $(LIT_REVIEW_DOCS) $(MODULE_DOCS)
DOC_OUTPUTS := $(patsubst %.adoc,build/docs/%.html,$(DOC_SOURCES))

.PHONY: all docs validate check clean

all: docs

# Render every source after validating the complete set.
docs: validate $(DOC_OUTPUTS)

validate:
	@for src in $(DOC_SOURCES); do \
	  echo "validate $$src"; \
	  $(ASCIIDOCTOR) --failure-level=WARN -a attribute-missing=warn -S unsafe -o /dev/null "$$src" || exit 1; \
	done

check: docs
	$(RUBY) test/check-doc-xrefs.rb
	$(RUBY) bin/check-doc-xrefs.rb $(DOC_SOURCES)

build/docs/%.html: %.adoc
	@mkdir -p "$(@D)"
	$(ASCIIDOCTOR) --failure-level=WARN -a attribute-missing=warn -S unsafe -o "$@" "$<"

clean:
	rm -rf build/docs
