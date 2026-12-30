import Order.TruncatedRow

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned

variable {b : Record} {p : Period} {x y : b.Space} {t η ε : ℝ} {v : Copies b}

def cutEnergy (w : Window) (p : Period) (b : Record) (y : b.Space) (v : Copies b)
    (t : ℝ) (x : b.Space) :=
  (∑ e ∈ kept p b y v t, Gen.V w.m w.n ‖vectorAt p b x v e‖)/2

theorem truncated_energy (w : Window) (he : 0 < η) (ht : η ≤ t)
    (choice : Root.LiftChoice p b y v t) (hr : 8*t ≤ p.L)
    (card : (b.placed p x).card = b.fixed+b.free) (sep : separated p η (b.placed p x))
    (rel : b.rel p ε y x) (sm : ε ≤ 1/4) :
    |p.energy w.m w.n (points (b.placed p x)) - cutEnergy w p b y v t x| ≤
      ((b.fixed:ℝ)+b.free)*Swap.pairTail w η t/2 := by
  have central : ∀ z ∈ b.placed p x, z.1 ∈ p.domain := by
    rw [vertices_eq]
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact (wrap_spec p (b.pos x i)).1
  have unwrapped (z u : Plane) :
      Swap.potential w p (p.wrap z) (p.wrap u) = Swap.potential w p z u := by
    obtain ⟨r, hz⟩ := (wrap_spec p z).2
    obtain ⟨s, hu⟩ := (wrap_spec p u).2
    rw [← sub_eq_iff_eq_add.mpr hz, ← sub_eq_iff_eq_add.mpr hu]
    exact Swap.potential_shift w p z u r s
  have energy : p.energy w.m w.n (points (b.placed p x)) =
      (∑ i : b.Label, ∑ j : b.Label, Swap.potential w p (b.pos x i) (b.pos x j))/2 := by
    rw [Swap.period_energy w he sep (by linarith only [he, ht, hr]) central,
      one_div, ← div_eq_inv_mul, vertices_eq, sum_image (labels_injective card).injOn]
    apply congrArg (fun r : ℝ => r/2)
    refine sum_congr rfl fun i _ => ?_
    rw [Swap.row, sum_image (labels_injective card).injOn]
    exact sum_congr rfl fun j _ => unwrapped (b.pos x i) (b.pos x j)
  rw [energy, cutEnergy, ← Fintype.sum_ite_mem (kept p b y v t), Fintype.sum_prod_type,
    ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    truncated_row w he ht choice hr card sep rel sm i).trans_eq ?_)
  simp [Record.Label, nsmul_eq_mul]

end Orient.Vib.Pinned
