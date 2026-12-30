import Order.QuietEdge
import Order.RingRange
import Order.EdgeTuning

/-! The edge plateau follows from the wall tests at the root and
its six neighbours. Only the values in the tested patch are used. -/
noncomputable section
open LJ LJ.Local Real Finset Filter
open scoped Classical
namespace Orient.Rec
open Concrete

variable {i : ℕ} {a : Params} {P X T : Patch}

def marginOK (a : Params) (i : ℕ) (P : Patch) :=
  ∀ v ∈ patch (a.R i) true, ∀ k ≤ a.topBit i, ∀ z ∈ lengths P v k,
    √(2^k)*z/a.b ≤ 1-2/(a.R i:ℝ)

lemma margin_quiet (hb : 0 < a.b) (pass : marginOK a i P)
    (v) (hv : v ∈ patch (a.R i) true) (k) (hk : k ≤ a.topBit i) :
    Fibre.Quiet a.b k (fun z => P (v+z)) := by
  intro f hf
  have h := pass v hv k hk _ (List.mem_map_of_mem hf)
  exact (div_le_one hb).mp (h.trans (sub_le_self _ (by positivity)))

lemma edge_plateau (hb : 0 < a.b) (hr : LargeR a)
    (size : 10*a.b+2*(a.C₁*a.lam*(a.R i:ℝ)^(1/8:ℝ))/2^(a.topBit i) ≤ a.c₁*a.τ)
    (aff : Vib.AffinePatch T) (pass : marginOK a i P)
    (pos : ∀ v ∈ patch (a.R i) true, ‖(P-T) v‖ ≤ a.C₁*a.lam*(a.R i:ℝ)^(1/8:ℝ))
    (v) (hv : v ∈ patch (a.R i) true)
    (lo : 9*a.R i ≤ 10*(rad v+1)) (hi : 10*rad v ≤ 61*a.R i+10) (k : Fin 6) :
    ‖(P-T) v-(P-T) (v+eu k)‖ ≤ a.c₁*a.τ := by
  refine le_trans (quiet_edge (v := v) aff hb.le (margin_quiet hb pass v hv) ?_ ?_ k) size
  · intro m
    have e : eu m ∈ ball (2*2^(a.topBit i)) := by
      rw [Fibre.in_ball,Rigid.hex_one.mpr (show ∃ u, eu m = eu u from ⟨m,rfl⟩)]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact margin_quiet hb pass _ (edge_inside hr lo hi e) 0 (Nat.zero_le _)
  exact fun u hu => pos _ (edge_inside hr lo hi hu)

lemma regular_patch (hR : 0 < a.R i) (hc : 0 < a.C₁) (he : 0 < a.c₁*a.τ)
    (hl : 0 < a.lam) (hb : 0 < a.b) (hr : LargeR a)
    (size : 10*a.b+2*(a.C₁*a.lam*(a.R i:ℝ)^(1/8:ℝ))/2^(a.topBit i) ≤ a.c₁*a.τ)
    (aff : Vib.AffinePatch T) (pass : marginOK a i P)
    (agree : ∀ v ∈ patch (a.R i) true, X v = P v)
    (pos : ∀ v ∈ extend (patch (a.R i) true), ‖(X-T) v‖ ≤ a.C₁*a.lam*(a.R i:ℝ)^(1/8:ℝ))
    (avg : ∀ k ∈ Icc 1 (12*Nat.clog 2 (a.R i)), 0 < mesh a (a.R i) k ∧
      ∀ D ∈ rectangles a (a.R i) k, ‖mean D (X-T)‖ ≤
        a.C₁*a.lam*((a.R i:ℝ)/mesh a (a.R i) k)^(1/8:ℝ)) :
    regularity a i X T = 1 := by
  have eq (v) (hv : v ∈ patch (a.R i) true) : (X-T) v = (P-T) v := by
    simp only [Pi.sub_apply,agree v hv]
  refine old_regularity hR hc he hl pos ?_ ?_ avg
  · intro v hv lo hi k
    have e : eu k ∈ ball (2*2^(a.topBit i)) := by
      rw [Fibre.in_ball,Rigid.hex_one.mpr (show ∃ u, eu k = eu u from ⟨k,rfl⟩)]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [eq _ hv,eq _ (edge_inside hr lo hi e)]
    exact edge_plateau hb hr size aff pass (fun u h => by rw [← eq _ h]; exact pos _ (Swap.in_extended h))
      v hv lo hi k
  intro v lo hi k hk z hz
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hz
  have e := Fibre.test_shift (s := 2^k) (z := 0)
    (X := fun u => X (v+u)) (Y := fun u => P (v+u))
    (one_le_pow₀ (by decide)) (fun u hu => by rw [agree _ (margin_inside hr lo hi hk hu),add_zero]) hf
  rw [e]
  exact pass v (Swap.in_patch (by omega) (by omega)) k hk _ (List.mem_map_of_mem hf)

end Orient.Rec
