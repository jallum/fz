defmodule Trickle do
  def loop(0, acc), do: acc

  def loop(n, acc) do
    case rem(n, 64) == 0 do
      false -> loop(n - 1, acc + 1)
      true -> loop(n - 1, acc + length(Enum.to_list(n..(n + 3))))
    end
  end

  def main, do: loop(8_500_000, 0)
end

IO.inspect(Trickle.main())
