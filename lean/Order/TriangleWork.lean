import Order.PinnedTriangle

/-! The orbit of three directions is the set of sides of a triangle.
Pair reindexing places all three sides in one set of coordinates before
the mean offsets are compared with their lattice values. -/
noncomputable section
open LJ LJ.Low Real Finset
namespace Orient.Vib.Pinned
open Concrete

variable {ι : Type} [Fintype ι] {N : ℕ} {Z X : ι → Patch} {l m n ε : ℝ}

lemma wave_sum (r : ℝ) (A B : ι → ℝ) :
    (∑ i, wave m n l r (A i) (B i)) = wave m n l r (∑ i, A i) (∑ i, B i) := by
  simp only [wave,mode,mul_sum,← sum_sub_distrib,sum_div]

lemma spring_orbit {v : Lattice} (hl : 0 < l) (hv : 0 < ‖pt v‖)
    (a b : Plane) :
    spring (triPoint l v) a m n + spring (triPoint l (R v)) b m n +
      spring (triPoint l (R (R v))) (b-a) m n =
      wave m n l ‖pt v‖ (proj v a + proj (R v) b + proj (R (R v)) (b-a))
        (‖a‖^2 + ‖b‖^2 + ‖b-a‖^2) := by
  have e (w : Lattice) (h : 0 < ‖pt w‖) (x : Plane) :
      spring (triPoint l w) x m n = wave m n l ‖pt w‖ (proj w x) (‖x‖^2) := by
    have ne : triPoint l w ≠ 0 := by
      apply norm_pos_iff.mp
      rw [pt_scale,norm_smul,Real.norm_of_nonneg hl.le]
      exact mul_pos hl h
    rw [spring,pair_second m n ne,pair_form m n l hl w h]
  rw [e v hv,e (R v) (by simpa only [norm_R] using hv),e (R (R v)) (by simpa only [norm_R] using hv)]
  simp only [norm_R,wave,mode]
  ring

lemma Consistent.orbit_error (h : Consistent N Z X) (hl : 0 < l)
    (v : Lattice) (hv : hex v ≤ N) (hr : 0 < ‖pt v‖)
    (perturb : ∀ i a b, hex a ≤ N → hex b ≤ N → ‖pt (b-a)‖ = ‖pt v‖ →
      ∀ q, |spring (Z i b - Z i a) q m n - spring (triPoint l (b-a)) q m n| ≤
        ε*‖q‖^2) :
    |orbit (form Z X m n) v - wave m n l ‖pt v‖ (triangleLong X v) (orbit (grad X) v)| ≤
      ε*orbit (grad X) v := by
  have hR : hex (R v) ≤ N := (hex_R _).trans_le hv
  have far (i) := perturb i v (R v) hv hR (by rw [← R_two,norm_R,norm_R])
  simp only [← R_two] at far
  have first (i) := perturb i 0 v (Nat.zero_le _) hv (by simp)
  have second (i) := perturb i 0 (R v) (Nat.zero_le _) hR (by simp)
  simp only [sub_zero] at first second
  let a := edge X v
  let b := edge X (R v)
  have last : form Z X m n (R (R v)) =
      ∑ i, spring (Z i (R v)-Z i v) (b i-a i) m n := by
    rw [R_two]
    simp only [a,b,edge,sub_sub_sub_cancel_right]
    exact (h v (R v) hv hR _ (spring_covariant m n)).symm
  rw [← h.triangle v hv,triangleLong,← wave_sum,orbit,last,form,form,
    ← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  change |spring _ (a i) m n + spring _ (b i) m n + spring _ (b i-a i) m n -
    wave m n l ‖pt v‖ (proj v (a i)+proj (R v) (b i)+proj (R (R v)) (b i-a i))
      (‖a i‖^2+‖b i‖^2+‖b i-a i‖^2)| ≤ _
  rw [← spring_orbit hl hr,add_sub_add_comm,add_sub_add_comm,mul_add,mul_add]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add (first i (a i)) (second i (b i)))) (far i (b i-a i)))

lemma Consistent.polar_error (h : Consistent N Z X) (hl : 0 < l)
    (v : Lattice) (hv : hex v ≤ N) (hr : 0 < ‖pt v‖)
    (perturb : ∀ i a b, hex a ≤ N → hex b ≤ N → ‖pt (b-a)‖ = ‖pt v‖ →
      ∀ q, |spring (Z i b - Z i a) q m n - spring (triPoint l (b-a)) q m n| ≤
        ε*‖q‖^2) :
    |orbit (form Z X m n) v - wave m n l ‖pt v‖ (polar X v) (orbit (grad X) v)| ≤
      ε*orbit (grad X) v := by
  have a := h.orbit_error hl v hv hr perturb
  have b := h.orbit_error (m := m) (n := n) (ε := ε) hl (-v)
    ((hex_neg _).trans_le hv) (by simpa only [pt_neg,norm_neg] using hr)
    (by simpa only [pt_neg,norm_neg] using perturb)
  have even {F : Lattice → ℝ} (e : ∀ w, hex w ≤ N → F (-w) = F w) :
      orbit F (-v) = orbit F v := by
    rw [orbit,orbit,R_neg,R_neg,e _ hv,e _ (by rwa [hex_R]),e _ (by rwa [hex_R,hex_R])]
  rw [pt_neg,norm_neg,even (fun _ h' => h.form_neg h' m n),even (fun _ h' => h.grad_neg h')] at b
  have mid (x y g : ℝ) : wave m n l ‖pt v‖ ((x+y)/2) g =
      (wave m n l ‖pt v‖ x g+wave m n l ‖pt v‖ y g)/2 := by unfold wave mode; ring
  rw [polar,mid,abs_le]
  constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp b).2]

end Orient.Vib.Pinned
