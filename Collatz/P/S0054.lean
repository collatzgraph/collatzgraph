import Collatz.S.S0054

theorem Collatz.P.S0054 : Collatz.S.S0054 := by
  intro hproduct hbound n j hn hj hgap hrise
  by_contra! hlarge
  -- Without a small odd term the product estimate applies one above the cutoff.
  have h := hproduct n j 1500000001 hn (by decide) hrise (fun i hi ho => hlarge i hi ho)
  have impossible := hbound 1500000001 _ j (by decide) hj hgap h
  omega
