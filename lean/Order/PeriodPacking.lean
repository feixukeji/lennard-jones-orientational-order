import Order.Wedge

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Wedge

theorem period_packing {ι : Type} {S : Finset ι} {p : Period} {l : ℝ}
    (hl : 0 < l) (low : l ≤ p.L) (Y : ι → Plane)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → l/32 ≤ ‖Y i - Y j‖)
    (x : Plane) (inside : ∀ i ∈ S, ‖Y i-x‖ ≤ 10*p.L)
    (z : Plane) (hit : ∀ i ∈ S, sepDist p (Y i) z < 2*l) :
    (S.card:ℝ) ≤ 53^2*261^2 := by
  let Z (v : Lattice) := z + p.shift v
  have copy (i) (hi : i ∈ S) : ∃ v, ‖Y i - Z v‖ ≤ 2*l := by
    have close := hit i hi
    rw [p.sep_symm] at close
    obtain ⟨v,hv⟩ := p.sep_approx close
    refine ⟨v,?_⟩
    unfold Z
    rw [norm_sub_rev,add_sub_right_comm]
    exact hv.le
  choose! u hu using copy
  have apart : Sep p.L Z (S.image u) := by
    intro v _ w _ ne
    unfold Z
    rw [add_sub_add_left_eq_sub]
    exact Root.period_gap ne
  have radius (v) (hv : v ∈ S.image u) : ‖Z v - x‖ ≤ 12*p.L := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Y i) _).trans ?_
    rw [norm_sub_rev _ (Y i)]
    linarith only [hu i hi,inside i hi,low]
  have count : ((S.image u).card:ℝ) ≤ 53^2 := by
    have hp := p.pos
    refine (Root.count_disc hp (by positivity : 0 ≤ 12*p.L) apart x radius).trans_eq ?_
    rw [show 4*(12*p.L)/p.L = 48 from (div_eq_iff hp.ne').mpr (by ring)]
    norm_num
  have each (v : Lattice) : ((S.filter fun i => u i = v).card:ℝ) ≤ 261^2 := by
    have gap : Sep (l/32) Y S := sep
    refine (Root.count_disc (by positivity : 0 < l/32) (by positivity : 0 ≤ 2*l)
      (gap.mono (filter_subset _ _)) (Z v) ?_).trans_eq ?_
    · intro i hi
      obtain ⟨mem,eq⟩ := mem_filter.mp hi
      rw [← eq]
      exact hu i mem
    rw [show 4*(2*l)/(l/32) = 256 from (div_eq_iff (by positivity)).mpr (by ring)]
    norm_num
  rw [card_eq_sum_card_image u S,Nat.cast_sum]
  refine (sum_le_sum fun v _ => each v).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right count (sq_nonneg _)

end Orient.Vib.Wedge
