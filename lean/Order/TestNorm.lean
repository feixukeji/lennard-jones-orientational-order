import Order.DynamicOffset

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

lemma testCoords_bound {b : Record} {m : ℕ} (d : TestIndex b m)
    (X : Patch) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ v ∈ ball (4*2^d.2.1.val), ‖X v‖^2 ≤ B) :
    ‖testCoords d X‖^2 ≤ 55296*B := by
  let s : ℕ := 2^d.2.1.val
  let M := 12*s
  have hs : 0 < s := by unfold s; positivity
  have hm : 0 < M := by unfold M; positivity
  have fit : Block.Fits (ball (4*s)) M := by
    intro v hv w hw
    have a := Rec.Fibre.in_ball.mp hv
    have c := Rec.Fibre.in_ball.mp hw
    unfold hex rad at a c
    unfold M
    omega
  let p : Block.Frame (ball (4*s)) M := ⟨(⟨0,hm⟩,⟨0,hm⟩),fit⟩
  let u := p.extend X
  have point (i : Vib.Sites M) : ‖u i‖^2 ≤ B := by
    unfold u
    by_cases hi : ∃ v ∈ ball (4*s), p.atSite v = i
    · obtain ⟨v,hv,rfl⟩ := hi
      rw [p.extend_on X hv]
      exact h v hv
    push Not at hi
    rw [p.extend_off X hi,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact hb
  have mass : squares u ≤ (M:ℝ)^2*B := by
    unfold squares
    refine (sum_le_sum fun i _ => point i).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    simp [Vib.Sites,pow_two]
  have agree (v) (hv : v ∈ ball (4*s)) : X v = periodic u p.base v + 0 := by
    rw [add_zero,FinVol.reindex p.pos]
    exact (p.extend_on X hv).symm
  let F := (tests (2^d.2.1.val)).get d.2.2
  have mem : F ∈ tests s := List.get_mem _ d.2.2
  have eq := Rec.Fibre.test_shift (z := 0) hs agree mem
  change ‖fourCoords (F X)‖^2 ≤ _
  rw [fourCoords_norm,← Mod.four_norm,eq]
  refine (Mod.test_bound hs (by unfold M; omega : 8*s ≤ M) u p.base mem).trans ?_
  have bound := (Mod.edges_bound u).trans (mul_le_mul_of_nonneg_left mass (by norm_num))
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 32)).trans_eq ?_
  unfold M
  push_cast
  ring

end Orient.Vib.Pinned.Net
