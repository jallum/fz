defmodule EnumChain do
  def main do
    xs = Enum.to_list(1..640_000)
    ys = Enum.map(xs, fn x -> x + 1 end)
    zs = Enum.filter(ys, fn x -> rem(x, 2) == 0 end)
    length(zs)
  end
end

IO.inspect(EnumChain.main())
