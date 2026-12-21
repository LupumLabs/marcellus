# frozen_string_literal: true

require "asciidoctor"
require "cgi"
require "pathname"
require "set"

module DocXrefs
  module_function

  def check(sources, error: $stderr)
    documents = render(sources)
    known_outputs = documents.keys.to_set
    errors = documents.flat_map do |output, document|
      broken_links(output, document, documents, known_outputs)
    end

    errors.sort.uniq.each { |message| error.puts(message) }
    errors.empty?
  rescue Errno::ENOENT => exception
    error.puts(exception.message)
    false
  end

  def render(sources)
    sources.to_h do |source|
      path = Pathname.new(source).cleanpath
      html = Asciidoctor.convert_file(
        path.to_s,
        safe: :unsafe,
        header_footer: true,
        to_file: false,
        attributes: { "attribute-missing" => "warn" }
      )
      [path.sub_ext(".html"), { ids: ids(html), hrefs: hrefs(html) }]
    end
  end
  private_class_method :render

  def ids(html)
    html.scan(/\bid="([^"]+)"/).flatten.map { |id| CGI.unescape_html(id) }.to_set
  end
  private_class_method :ids

  def hrefs(html)
    html.scan(/\bhref="([^"]+)"/).flatten.map { |href| CGI.unescape_html(href) }
  end
  private_class_method :hrefs

  def broken_links(output, document, documents, known_outputs)
    document.fetch(:hrefs).map do |href|
      next if external?(href)

      path, fragment = href.split("#", 2)
      target = target_output(output, path)
      next unless path.empty? || target.extname == ".html"

      if !known_outputs.include?(target)
        "#{output}: unresolved document xref #{href.inspect}"
      elsif fragment && !documents.fetch(target).fetch(:ids).include?(fragment)
        "#{output}: unresolved anchor xref #{href.inspect}"
      end
    end.compact
  end
  private_class_method :broken_links

  def external?(href)
    href.start_with?("/", "//") || href.match?(/\A[a-z][a-z0-9+.-]*:/i)
  end
  private_class_method :external?

  def target_output(output, path)
    return output if path.empty?

    output.dirname.join(path).cleanpath
  end
  private_class_method :target_output
end

if $PROGRAM_NAME == __FILE__
  abort "usage: #{$PROGRAM_NAME} SOURCE..." if ARGV.empty?

  exit(DocXrefs.check(ARGV) ? 0 : 1)
end
