defmodule Fanin do
  def sender(r, 0), do: send(r, :done)

  def sender(r, n) do
    send(r, {:v, n})
    sender(r, n - 1)
  end

  def recv(0, acc), do: acc

  def recv(k, acc) do
    receive do
      {:v, n} -> recv(k, acc + n)
      :done -> recv(k - 1, acc)
    end
  end

  def spawn_all(_, 0), do: :ok

  def spawn_all(me, k) do
    spawn(fn -> sender(me, 100_000) end)
    spawn_all(me, k - 1)
  end

  def main do
    spawn_all(self(), 8)
    recv(8, 0)
  end
end

IO.inspect(Fanin.main())
