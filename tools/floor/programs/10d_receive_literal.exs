# send "false" to self and receive it through two literal clauses
defmodule Main do
  def loop(0, _b, s), do: s
  def loop(n, b, s) do
    send(self(), b)

    r =
      receive do
        "true" -> 1
        "false" -> 2
      end

    loop(n - 1, b, s + r)
  end

  def main() do
    n = String.to_integer(hd(System.argv()))
    b = :binary.copy("f", 1) <> "alse"
    IO.inspect(loop(n, b, 0))
  end
end

Main.main()
