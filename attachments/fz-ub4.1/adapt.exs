defmodule AuditCandidates do
  @definitions [:def, :defp, :defmacro, :defmacrop, :defguard, :defguardp, :@]
  @spellings %{dbg: "IO.inspect", panic: ":erlang.error"}

  def form(source) do
    with {:ok, quoted} <- Code.string_to_quoted(source, columns: true, token_metadata: true) do
      forms = case quoted do
        {:__block__, _, forms} -> forms
        other -> [other]
      end

      {lines, replacements} = {String.split(source, "\n"), replacements(quoted)}
      lines = lines |> Enum.with_index(1) |> Enum.map(fn {line, i} ->
        Enum.reduce(Map.get(replacements, i, []), line, &replace/2)
      end)

      rewritten = case Enum.chunk_by(forms, &definition?/1) |> Enum.filter(&definition?(hd(&1))) do
        [definitions] -> wrap(lines, forms, definitions)
        [] -> lines
        _ -> lines
      end
      {:ok, Enum.join(rewritten, "\n")}
    end
  end

  defp replacements(quoted) do
    {_, locations} = Macro.prewalk(quoted, [], fn
      {name, meta, [arg]} = node, acc when is_map_key(@spellings, name) and arg != nil ->
        {node, [{meta[:line], meta[:column], name} | acc]}
      node, acc ->
        {node, acc}
    end)
    locations
    |> Enum.group_by(&elem(&1, 0))
    |> Map.new(fn {line, spans} -> {line, Enum.sort_by(spans, &elem(&1, 1), :desc)} end)
  end

  defp replace({_, column, name}, line) do
    {before, rest} = String.split_at(line, column - 1)
    case String.split_at(rest, String.length(Atom.to_string(name))) do
      {token, after_token} -> if token == Atom.to_string(name), do: before <> @spellings[name] <> after_token, else: line
    end
  end

  defp definition?({name, meta, _}) when name in @definitions, do: meta[:column] == 1
  defp definition?(_), do: false

  defp wrap(lines, forms, definitions) do
    if Enum.any?(forms, fn
      {:defmodule, _, [{:__aliases__, _, [:Main]}, _]} -> true
      _ -> false
    end) do
      lines
    else
      {_, first, _} = hd(definitions)
      {_, last, _} = List.last(definitions)
      last_line = last[:end][:line] ||
        case Enum.drop_while(forms, &(&1 != List.last(definitions))) do
          [_, {_, next, _} | _] -> next[:line] - 1
          [_] -> length(lines)
          _ -> last[:line]
        end
      {before, rest} = Enum.split(lines, first[:line] - 1)
      {inside, after_defs} = Enum.split(rest, last_line - first[:line] + 1)
      inside = Enum.map(inside, fn line -> if line == "", do: "", else: "  " <> line end)
      main = if Enum.any?(definitions, &main?/1), do: ["", "Main.main()", ""], else: []
      before ++ ["defmodule Main do"] ++ inside ++ ["end"] ++ after_defs ++ main
    end
  end

  defp main?({:def, _, [{:main, _, args}, _]}), do: args in [[], nil]
  defp main?(_), do: false
end

[out] = System.argv()
File.mkdir_p!(out)
IO.stream(:stdio, :line)
|> Enum.each(fn line ->
  path = String.trim_trailing(line, "\n")
  source = File.read!(path)
  case AuditCandidates.form(source) do
    {:ok, candidate} when source != candidate ->
      File.write!(Path.join(out, Path.basename(path)), candidate)
    _ ->
      :ok
  end
end)
