module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace Erdos819

/-- A finite set `S ⊆ ZMod M` is a Sidon set modulo `M` if every unordered sum
`a + b` with `a, b ∈ S` has a unique representation. -/
def IsSidonMod {M : ℕ} (S : Finset (ZMod M)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- `p` and `p - 1` are coprime for every `p ≥ 1`. -/
lemma coprime_self_sub_one {p : ℕ} (hp : 1 ≤ p) : Nat.Coprime p (p - 1) := by
  have h : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
  rw [h]
  exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (p - 1))

/-- **Ruzsa's Sidon Set Construction (1993):**
For every prime `p ≥ 2`, there exists a Sidon set `S₀ ⊆ ZMod (p * (p - 1))`
of cardinality `p - 1`. -/
theorem exists_ruzsa_sidon_mod (p : ℕ) (hp : Nat.Prime p) :
    ∃ S₀ : Finset (ZMod (p * (p - 1))), S₀.card = p - 1 ∧ IsSidonMod S₀ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_le
  have hpm1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have : NeZero (p - 1) := ⟨Nat.ne_of_gt hpm1_pos⟩
  have hcop : Nat.Coprime p (p - 1) := coprime_self_sub_one hp1
  let e : ZMod (p * (p - 1)) ≃+* ZMod p × ZMod (p - 1) := ZMod.chineseRemainder hcop
  -- Primitive root `g` of `(ZMod p)ˣ`
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  let f : Fin (p - 1) → ZMod (p * (p - 1)) := fun x =>
    e.symm (((g ^ x.val : (ZMod p)ˣ) : ZMod p), (x.val : ZMod (p - 1)))
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h2 : (x.val : ZMod (p - 1)) = (y.val : ZMod (p - 1)) := by
      have := congrArg (fun z => (e z).2) hxy
      simpa [f] using this
    have hval : x.val = y.val := by
      have hx := ZMod.val_natCast_of_lt x.isLt
      have hy := ZMod.val_natCast_of_lt y.isLt
      rw [← hx, ← hy, h2]
    exact Fin.ext hval
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  · intro a ha b hb c hc d hd hab
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hd with ⟨v, _, rfl⟩
    have h1 : ((g ^ x.val : (ZMod p)ˣ) : ZMod p) + ((g ^ y.val : (ZMod p)ˣ) : ZMod p) =
              ((g ^ u.val : (ZMod p)ˣ) : ZMod p) + ((g ^ v.val : (ZMod p)ˣ) : ZMod p) := by
      have := congrArg (fun z => (e z).1) hab
      simpa [f, map_add] using this
    have h2 : (x.val : ZMod (p - 1)) + (y.val : ZMod (p - 1)) =
              (u.val : ZMod (p - 1)) + (v.val : ZMod (p - 1)) := by
      have := congrArg (fun z => (e z).2) hab
      simpa [f, map_add] using this
    have hmod : (x.val + y.val) % (p - 1) = (u.val + v.val) % (p - 1) := by
      have hcast : ((x.val + y.val : ℕ) : ZMod (p - 1)) = ((u.val + v.val : ℕ) : ZMod (p - 1)) := by
        simpa [Nat.cast_add] using h2
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    have hpow_eq : g ^ (x.val + y.val) = g ^ (u.val + v.val) :=
      pow_eq_pow_iff_modEq.mpr (by rw [hord]; exact hmod)
    have hprod : ((g ^ x.val : (ZMod p)ˣ) : ZMod p) * ((g ^ y.val : (ZMod p)ˣ) : ZMod p) =
                 ((g ^ u.val : (ZMod p)ˣ) : ZMod p) * ((g ^ v.val : (ZMod p)ˣ) : ZMod p) := by
      have := congrArg (fun w : (ZMod p)ˣ => (w : ZMod p)) hpow_eq
      simpa [pow_add, Units.val_mul] using this
    set gx : ZMod p := ((g ^ x.val : (ZMod p)ˣ) : ZMod p)
    set gy : ZMod p := ((g ^ y.val : (ZMod p)ˣ) : ZMod p)
    set gu : ZMod p := ((g ^ u.val : (ZMod p)ˣ) : ZMod p)
    set gv : ZMod p := ((g ^ v.val : (ZMod p)ˣ) : ZMod p)
    have hquad : (gx - gu) * (gx - gv) = 0 := by
      calc
        (gx - gu) * (gx - gv) = gx * (gx + gy - (gu + gv)) - (gx * gy - gu * gv) := by ring
        _ = 0 := by rw [h1, hprod]; ring
    rcases mul_eq_zero.mp hquad with hxu | hxv
    · have hgu : (g ^ x.val : (ZMod p)ˣ) = g ^ u.val := Units.ext (sub_eq_zero.mp hxu)
      have hxu_mod : x.val % (p - 1) = u.val % (p - 1) := by
        have := pow_eq_pow_iff_modEq.mp hgu
        rwa [hord] at this
      have hxu_eq : x = u := Fin.ext (by rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt u.isLt] at hxu_mod)
      subst hxu_eq
      left
      exact ⟨rfl, add_left_cancel hab⟩
    · have hgv : (g ^ x.val : (ZMod p)ˣ) = g ^ v.val := Units.ext (sub_eq_zero.mp hxv)
      have hxv_mod : x.val % (p - 1) = v.val % (p - 1) := by
        have := pow_eq_pow_iff_modEq.mp hgv
        rwa [hord] at this
      have hxv_eq : x = v := Fin.ext (by rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt v.isLt] at hxv_mod)
      subst hxv_eq
      right
      refine ⟨rfl, ?_⟩
      rw [add_comm (f u) (f x)] at hab
      exact add_left_cancel hab

end Erdos819
