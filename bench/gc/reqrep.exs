defmodule Reqrep do
  def serve do
    receive do
      {from, xs} ->
        send(from, Enum.map(xs, fn x -> x + 1 end))
        serve()

      :stop ->
        :ok
    end
  end

  def loop(0, _, _, acc), do: acc

  def loop(n, child, xs, acc) do
    send(child, {self(), xs})

    r =
      receive do
        ys -> ys
      end

    loop(n - 1, child, xs, acc + hd(r))
  end

  def main do
    child = spawn(fn -> serve() end)
    r = loop(20_000, child, Enum.to_list(1..256), 0)
    send(child, :stop)
    r
  end
end

IO.inspect(Reqrep.main())
