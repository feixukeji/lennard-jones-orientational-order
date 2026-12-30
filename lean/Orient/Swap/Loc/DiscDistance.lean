import Orient.Swap.Loc.DiscEdges

noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {j : ℕ} {l : ℕ → ℝ} {p : Period} {ν : Channel} {B : Cloud}
  {F Y : Patch} {v w : Lattice}

lemma ext_new (hv : v ∈ extend (patch (a.R j) false)) :
    rad v ≤ 5*a.R j+a.R j/2+1 := by
  rcases Finset.mem_union.mp hv with h|h
  · exact (refill_patch.mp h).trans (Nat.le_succ _)
  obtain ⟨⟨w,k⟩,mem,rfl⟩ := Finset.mem_image.mp h
  exact (spoke_rad w k).2.trans (Nat.succ_le_succ (refill_patch.mp (Finset.mem_product.mp mem).1))

namespace Source
variable (h : Source a j l p ν B F)
include h

lemma field_edge (pert : Perturbed a j l p ν F Y) (hv : rad v ≤ 6*a.R j)
    (k : Fin 6) (hw : rad (v+eu k) ≤ 6*a.R j) :
    ‖Y (v+eu k)-Y v-basis (l j) (angle (a.R j) p ν) k‖ ≤ l j*a.τ/1000 := by
  have e : fitted a j l p ν (v+eu k)-fitted a j l p ν v =
      basis (l j) (angle (a.R j) p ν) k := by
    simp only [fitted,motion,triPoint_add,map_add,add_sub_add_left_eq_sub,
      add_sub_cancel_left,basis]
  rw [← e,sub_sub_sub_comm]
  exact h.edges pert _ hv k hw

lemma edge_length (pert : Perturbed a j l p ν F Y) (hv : rad v ≤ 6*a.R j)
    (k : Fin 6) (hw : rad (v+eu k) ≤ 6*a.R j) :
    ‖Y (v+eu k)-Y v‖ ∈ Icc (0.99*l j) (1.01*l j) := by
  have b := (abs_norm_sub_norm_le _ _).trans (h.field_edge pert hv k hw)
  rw [basis_norm h.size.pos] at b
  have p := h.size.pos
  have t := mul_le_of_le_one_right p.le h.size.τ.τ.2
  constructor <;> linarith [abs_le.mp b]

lemma field_close (pert : Perturbed a j l p ν F Y) (hv : rad v ≤ 5*a.R j+a.R j/2+1)
    (hw : rad w ≤ 6*a.R j) (near : ‖Y w-Y v‖ < 1.4*l j) : hex (w-v) ≤ 1 := by
  let T := fitted a j l p ν
  let d := fun u => Y (v+u)-T (v+u)
  have hl := h.size.pos
  have hR := h.size.big
  have e₁ : ‖Y v-T v‖ ≤ smallDisp (a.R j) (l j) := h.filled_near pert (by omega)
  have e₂ : ‖Y w-T w‖ ≤ smallDisp (a.R j) (l j) := h.filled_near pert hw
  have lo : 0.85*l j*hex (w-v) ≤ ‖T w-T v‖ := by
    unfold T fitted
    rw [motion_dist]
    exact hex_lower hl _
  have size : 100*hex (w-v) ≤ a.R j := by
    have t := h.size.toBandSize.unit
    unfold smallDisp at t e₁ e₂
    rw [norm_sub_rev] at e₂
    have b : l j*(100*hex (w-v)) ≤ l j*a.R j := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (T w) (Y w) (T v),
        norm_sub_le_norm_sub_add_norm_sub (Y w) (Y v) (T v)]
    exact_mod_cast (le_of_mul_le_mul_left b hl)
  have inc (u) (hu : hex u ≤ hex (w-v)) : rad (v+u) ≤ 6*a.R j := by
    have g := (le_max_left (rad u) _).trans hu
    simp only [rad,Prod.fst_add,Prod.snd_add] at g hv ⊢
    omega
  have lip := path_lip (D := d) (R := hex (w-v)) (by positivity : 0 ≤ l j/1000) le_rfl
    (fun u hu i hi => by
      have b := h.edges pert _ (inc u hu) i (by rw [add_assoc]; exact inc _ hi)
      unfold d
      rw [← add_assoc]
      exact b.trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hl.le h.size.τ.τ.2) (by norm_num)))
  unfold d at lip
  rw [add_sub_cancel,add_zero,sub_sub_sub_comm,norm_sub_rev] at lip
  by_contra! bad
  have e : (2:ℝ) ≤ hex (w-v) := by exact_mod_cast (by omega : 2 ≤ hex (w-v))
  linarith [mul_le_mul_of_nonneg_left e hl.le,
    (abs_le.mp (abs_norm_sub_norm_le (T w-T v) (Y w-Y v))).2]

lemma field_sep (pert : Perturbed a j l p ν F Y) (hv : rad v ≤ 5*a.R j+a.R j/2+1)
    (hw : rad w ≤ 6*a.R j) (ne : w ≠ v) : 0.99*l j ≤ ‖Y w-Y v‖ := by
  have hl := h.size.pos
  have r := h.size.big
  by_contra! short
  have u := h.field_close pert hv hw (by linarith)
  have e : hex (w-v) = 1 := by
    by_contra bad
    apply ne
    simp [hex,rad] at bad u
    simp [Prod.ext_iff]; omega
  obtain ⟨i,hi⟩ := Rigid.hex_one.mp e
  rw [sub_eq_iff_eq_add'.mp hi] at short hw
  exact short.not_ge (h.edge_length pert (by omega) i hw).1

lemma field_inj (pert : Perturbed a j l p ν F Y) :
    InjOn Y ↑(extend (patch (a.R j) false)) := by
  intro w hw v hv eq
  by_contra ne
  have b := ext_new hw
  have r := h.size.big
  have l := h.field_sep pert (ext_new hv) (by omega) ne
  rw [eq,sub_self,norm_zero] at l
  linarith [h.size.pos]

end Source
end Orient.Swap
