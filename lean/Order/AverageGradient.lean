import Order.PinGradient
import Orient.Rec.Margin

noncomputable section
open LJ LJ.Local Finset Real
namespace Orient.Vib.Pinned.Net

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

include G in
lemma free_apart (hl : 0 < l) (hq : q ≤ 1/100)
    (card : (b.placed p y).card = b.fixed + b.free) : Rec.Apart p (l/4) univ y := by
  have good (i : Fin b.free) : Good l q (lifted b p y) (p.wrap (y i)) := by
    have h := G.ext.good (G.ext.map i)
    rwa [G.ext.positions] at h
  exact by
    intro i _ j _ ne
    rw [← p.sep_wrap]
    refine lt_of_lt_of_le (show l/4 < l/2 by linarith) ?_
    by_contra! small
    obtain ⟨v,hv⟩ := p.sep_approx small
    have distinct : p.wrap (y i) + p.shift v ≠ p.wrap (y j) := by
      intro eq
      have e := congrArg p.wrap eq
      rw [p.wrap_shift (p.wrap_spec _).1,p.wrap_eq (p.wrap_spec _).1] at e
      have same : (Sum.inr i : Fin b.fixed ⊕ Fin b.free) = Sum.inr j :=
        labels_injective card (Prod.ext e rfl)
      exact ne (Sum.inr.inj same)
    have mem : p.wrap (y i) + p.shift v ∈ lifted b p y :=
      (lift_shift _ _ _ _).mpr (good i).1
    rw [sub_add_eq_add_sub] at hv
    exact hv.not_ge (Rec.good_gap hl (by linarith) (good j) mem distinct)

theorem local_gradient_sum (phys : Bool) (u : b.Space) (hl : 0 < l) (hq : q ≤ 1/100)
    (card : (b.placed p y).card = b.fixed + b.free)
    {D : ℝ} (hd : 0 ≤ D) :
    (∑ i, G.nearEnergy phys u (y i) D) ≤ (16*D/l+5)^2 * (2*G.gradient phys u) := by
  have apart := G.free_apart hl hq card
  unfold nearEnergy
  rw [sum_comm,← G.outgoing_sum phys u,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (G.outgoing_nn phys u i)
  rw [show 16*D/l = 4*D/(l/4) by ring]
  refine Rec.period_count (z := G.ext.layout.lift i) (by positivity : 0 < l/4) hd
    (apart.mono (filter_subset _ _)) ?_
  intro j hj
  rw [p.sep_symm]
  exact (mem_filter.mp hj).2

end Orient.Vib.Pinned.Net
