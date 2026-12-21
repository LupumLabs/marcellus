# frozen_string_literal: true

require "stringio"
require "tmpdir"

require_relative "../bin/check-doc-xrefs"

module DocXrefsRegression
  module_function

  def run
    cases = methods.grep(/\Acase_/).sort
    cases.each { |test_case| public_send(test_case) }
    puts "#{cases.length} xref regression cases passed"
  end

  def case_resolved_xrefs
    within_documents do |directory|
      write(directory, "index.adoc", <<~ADOC)
        = Index

        [[local]]
        == Local

        See <<local>> and xref:other.adoc#target[].
      ADOC
      write(directory, "other.adoc", <<~ADOC)
        = Other

        [[target]]
        == Target
      ADOC

      passed, errors = check(directory, "index.adoc", "other.adoc")
      assert(passed, errors)
    end
  end

  def case_missing_internal_anchor
    within_documents do |directory|
      write(directory, "index.adoc", "= Index\n\nSee <<missing>>.\n")

      passed, errors = check(directory, "index.adoc")
      assert(!passed && errors.include?("unresolved anchor xref"), errors)
    end
  end

  def case_missing_document
    within_documents do |directory|
      write(directory, "index.adoc", "= Index\n\nSee xref:missing.adoc[].\n")

      passed, errors = check(directory, "index.adoc")
      assert(!passed && errors.include?("unresolved document xref"), errors)
    end
  end

  def case_missing_cross_document_anchor
    within_documents do |directory|
      write(directory, "index.adoc", "= Index\n\nSee xref:other.adoc#missing[].\n")
      write(directory, "other.adoc", "= Other\n")

      passed, errors = check(directory, "index.adoc", "other.adoc")
      assert(!passed && errors.include?("unresolved anchor xref"), errors)
    end
  end

  def within_documents(&block)
    Dir.mktmpdir("check-doc-xrefs", &block)
  end
  private_class_method :within_documents

  def check(directory, *sources)
    errors = StringIO.new
    passed = Dir.chdir(directory) { DocXrefs.check(sources, error: errors) }
    [passed, errors.string]
  end
  private_class_method :check

  def write(directory, path, contents)
    File.write(File.join(directory, path), contents)
  end
  private_class_method :write

  def assert(condition, message)
    raise message unless condition
  end
  private_class_method :assert
end

DocXrefsRegression.run
