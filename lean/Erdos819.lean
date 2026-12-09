module

public import Erdos819.RuzsaSidon
public import Erdos819.OverlapLemma
public import Erdos819.Asymptotics

@[expose] public section

/-!
# Erdős Problem #819 — Breaking the 1991 Erdős–Freud `3/8` Lower Bound

Exports `Erdos819.PrimeGapHypothesis`, `Erdos819.erdos_819_prime_bound`,
`Erdos819.erdos_819_limsup`, and `Erdos819.erdos_819_liminf_of_prime_gaps`,
all proved with zero `sorry` and only the standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/
