import Orient.Rec.Fibre.Factor
import Orient.Swap.Str.Tests

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete

theorem old_regularity {a : Params} {i : ℕ} {P T : Patch}
    (hR : 0 < a.R i) (hc : 0 < a.C₁) (he : 0 < a.c₁*a.τ) (hl : 0 < a.lam) :
    let R := a.R i
    let V := patch R true
    (∀ v ∈ extend V, ‖(P-T) v‖ ≤ a.C₁*a.lam*(R:ℝ)^(1/8:ℝ)) →
    (∀ v ∈ V, 9*R ≤ 10*(rad v+1) → 10*rad v ≤ 61*R+10 → ∀ k : Fin 6,
      ‖(P-T) v - (P-T) (v+eu k)‖ ≤ a.c₁*a.τ) →
    (∀ v : Lattice, 2*R ≤ rad v → 4*rad v ≤ 23*R → ∀ k ≤ a.topBit i,
      ∀ z ∈ lengths P v k, Real.sqrt (2^k)*z/a.b ≤ 1-2/(R:ℝ)) →
    (∀ k ∈ Icc 1 (12*Nat.clog 2 R), 0 < mesh a R k ∧
      ∀ D ∈ rectangles a R k, ‖mean D (P-T)‖ ≤ a.C₁*a.lam*((R:ℝ)/mesh a R k)^(1/8:ℝ)) →
    regularity a i P T = 1 := by
  intro R V disp edge margin avg
  have pos : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have cap_one {c x : ℝ} (h : 0 < c) (le : x ≤ c) : cap c x = 1 :=
    Fibre.fall_one (by linarith only [h]) le
  have mul {x y : ℝ} (hx : x = 1) (hy : y = 1) : x*y = 1 := by rw [hx,hy,one_mul]
  unfold regularity
  dsimp only
  refine mul (mul (mul ?_ ?_) ?_) ?_
  · exact prod_eq_one fun v hv => cap_one (by positivity) (disp v hv)
  · apply prod_eq_one
    rintro ⟨v,k⟩ hv
    dsimp only
    split
    · rename_i hit
      obtain ⟨y,hy,lo,hi⟩ := hit
      have near : rad v ≤ rad y+1 ∧ rad y ≤ rad v+1 := by
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨Nat.le_succ _,Nat.le_succ _⟩
        · exact Swap.spoke_rad v k
        · exact Swap.spoke_rad v (k+1)
      have base : v ∈ V := (mem_product.mp (mem_filter.mp hv).1).1
      exact cap_one he (edge v base (by omega) (by omega) k)
    · rfl
  · refine prod_eq_one fun v hv => prod_eq_one fun k hk => List.prod_eq_one fun t ht => ?_
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    have band := (mem_filter.mp hv).2
    have bound := margin v band.1 band.2 k (Nat.le_of_lt_succ (mem_range.mp hk)) z hz
    apply Fibre.rise_one (by norm_num)
    exact (div_le_iff₀' pos).mp (by linarith only [bound])
  · refine prod_eq_one fun k hk => List.prod_eq_one fun t ht => ?_
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hm,bound⟩ := avg k hk
    exact cap_one (by positivity) (bound D hD)

end Orient.Rec
