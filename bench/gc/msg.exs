defmodule Msg do
  def serve do
    receive do
      {from, xs} ->
        send(from, [length(xs) | xs])
        serve()

      :stop ->
        :ok
    end
  end

  def loop(0, _, acc), do: acc

  def loop(n, child, acc) do
    send(child, {self(), [n, n + 1, n + 2, n + 3]})

    r =
      receive do
        ys -> ys
      end

    loop(n - 1, child, acc + length(r))
  end

  def main do
    child = spawn(fn -> serve() end)
    r = loop(200_000, child, 0)
    send(child, :stop)
    r
  end
end

IO.inspect(Msg.main())
