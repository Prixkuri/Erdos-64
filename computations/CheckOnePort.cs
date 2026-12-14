// PowerShell: Add-Type -Path .\CheckOnePort.cs; [OnePortCheck]::new(25).Run()
// Searches a superset of the power-free graphs: only C4, C8 and C16 are forbidden.
using System;
using System.Numerics;

public sealed class OnePortCheck
{
    readonly int n;
    readonly ulong[] neighbors;
    readonly int[] remaining;
    readonly bool secondPort;
    int chosenPort = -1;
    long rows, solutions;

    public OnePortCheck(int order) : this(order, false) {}

    // With two ports, fix only the root. Choose the second port when its
    // adjacency row is reached, so that all not-yet-processed vertices of
    // identical adjacency history remain interchangeable.
    public OnePortCheck(int order, bool twoPorts)
    {
        if (order < 3 || order > 63 || order % 2 != (twoPorts ? 0 : 1))
            throw new ArgumentException("order 3..63; odd for one port, even for two");
        secondPort = twoPorts;
        n = order;
        neighbors = new ulong[n];
        remaining = new int[n];
        Array.Fill(remaining, 3);
        remaining[0] = 2;
    }

    bool MakesForbiddenCycle(int x, int endpoint, ulong used, int distance)
    {
        if (x == endpoint) return distance == 3 || distance == 7 || distance == 15;
        if (distance == 15) return false;
        ulong choices = neighbors[x] & ~used;
        while (choices != 0) {
            int y = BitOperations.TrailingZeroCount(choices);
            ulong bit = 1UL << y;
            choices ^= bit;
            if (MakesForbiddenCycle(y, endpoint, used | bit, distance + 1)) return true;
        }
        return false;
    }

    void Row(int x, int known)
    {
        if (x == n) {
            if (secondPort && chosenPort < 0) return;
            if (solutions == 0) Console.WriteLine("first candidate neighbor masks: " + String.Join(",", neighbors));
            solutions++;
            return;
        }
        if (x == known) return;
        rows++;
        if (secondPort && chosenPort < 0 && x > 0 && remaining[x] > 0) {
            chosenPort = x;
            remaining[x]--;
            ChooseNeighbors(x, x + 1, known);
            remaining[x]++;
            chosenPort = -1;
        }
        ChooseNeighbors(x, x + 1, known);
    }

    void ChooseNeighbors(int x, int first, int known)
    {
        if (remaining[x] == 0) { Row(x + 1, known); return; }
        for (int y = first; y <= known && y + remaining[x] <= n; y++) {
            if (remaining[y] == 0) continue;
            if (y < known && y > first && neighbors[y - 1] == neighbors[y]) continue;
            if (y < known && MakesForbiddenCycle(x, y, 1UL << x, 0)) continue;
            ulong xbit = 1UL << x, ybit = 1UL << y;
            neighbors[x] |= ybit; neighbors[y] |= xbit;
            remaining[x]--; remaining[y]--;
            ChooseNeighbors(x, y + 1, Math.Max(known, y + 1));
            remaining[x]++; remaining[y]++;
            neighbors[x] ^= ybit; neighbors[y] ^= xbit;
        }
    }

    public string Run()
    {
        if (rows != 0) throw new InvalidOperationException("already searched");
        Row(0, 1);
        return "n=" + n + " rows=" + rows + " solutions=" + solutions;
    }
}
