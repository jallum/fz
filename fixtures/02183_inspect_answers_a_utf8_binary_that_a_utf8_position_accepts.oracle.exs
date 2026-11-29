defmodule Main do
  @spec bytes(binary) :: binary
  def bytes(text), do: text

  def main() do
    IO.puts(bytes(inspect(:x)))
    IO.puts(bytes(inspect([1, "two", 3.0], limit: 2)))
    IO.puts(bytes(inspect(<<255>>)))
  end
end

Main.main()
