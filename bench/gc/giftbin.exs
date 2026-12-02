defmodule Giftbin do
  def producer(r, 0, _pad), do: send(r, :done)

  def producer(r, n, pad) do
    send(r, <<n::64, pad::binary>>)
    producer(r, n - 1, pad)
  end

  def consumer(acc) do
    receive do
      :done -> acc
      b -> consumer(acc + byte_size(b))
    end
  end

  def main do
    me = self()
    pad = :binary.copy("x", 1016)
    spawn(fn -> producer(me, 100_000, pad) end)
    consumer(0)
  end
end

IO.inspect(Giftbin.main())
