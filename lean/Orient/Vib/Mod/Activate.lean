import Orient.Vib.Mod.Tail

/-! Concrete budget for changing the wall cutoff. The endpoint scores may
be chosen independently: only energies and laws enter this comparison. -/
noncomputable section
open MeasureTheory Real Finset Orient.Vib.FinVol Orient.Vib.Cpl
open scoped RealInnerProductSpace
namespace Orient.Vib.Mod

variable {M k l : ℕ} {a : Params} {U : Correction} {x c C t b : ℝ}

lemma Valid.ramp_dual (p : Valid a U x c C M) (hm : 8*2^l ≤ M)
    (n k : ℕ) (ht : 0 < t) (b s : ℝ) (j : Idx M l) (z v : Vec (dim M)) :
    ‖wallOp a j v‖^2 ≤ (1/(576*(rate a c*a.β*2^j.2.1.val))) *
      D₂ (ramp a U x n k l t b s) z v v := by
  have q : 8*2^j.2.1.val ≤ M :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ j.2.1.isLt))).trans hm
  have hc := p.forms.lo
  have hb := p.base
  have hβ := p.margin.beta
  refine (wall_dual hb hβ q ((pack M).symm v) j.1 j.2.2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((p.ramp_props n k l ht b s).2.1 z v)
    (by unfold rate; positivity : 0 ≤ 1/(576*(rate a c*a.β*2^j.2.1.val))))
  unfold rate
  exact le_of_eq (by field_simp; ring)

def EndAt (a : Params) (U : Correction) (x : ℝ) (n k : ℕ) (t b : ℝ)
    (E : Ensemble (dim M)) :=
  E.K = potential a U k x n t b ∧ E.P = measure (regularBase a U k x n) t

lemma with_ends {d : ℕ} (u v : Ensemble d) (F : ℝ → Ensemble d)
    (h : u.K = (F 0).K ∧ u.P = (F 0).P) (g : v.K = (F 1).K ∧ v.P = (F 1).P) :
    ∃ G : ℝ → Ensemble d, G 0 = u ∧ G 1 = v ∧
      ∀ s, (G s).K = (F s).K ∧ (G s).P = (F s).P := by
  refine ⟨fun s => if s = 0 then u else if s = 1 then v else F s,by simp,by simp,?_⟩
  intro s
  dsimp only
  split_ifs with a b
  · subst s; exact h
  · subst s; exact g
  exact ⟨rfl,rfl⟩

theorem activation (tr : MidpointTransport) (bl : BrascampLieb) :
    ∃ B > 0, ∀ {M k l : ℕ} {a : Params} {U : Correction} {x c C t b : ℝ},
    Valid a U x c C M → k ≤ l → 8*2^l ≤ M → 0 < t →
    1 ≤ rate a c*a.β → 2*a.c ≤ rate a c →
    ∀ n, ∀ u v : Ensemble (dim M),
    EndAt a U x n k t b u → EndAt a U x n l t b v →
    Nonempty (Ensemble.Activation u v (B*sites M*(step a k l)^2)) := by
  obtain ⟨A,hA,H⟩ := work_budget tr bl
  refine ⟨120*A,by positivity,?_⟩
  intro M k l a U x c C t b p h hm ht hr hc n u v hu hv
  let F := p.bridge h n ht b
  have left : u.K = (F 0).K ∧ u.P = (F 0).P := by
    change u.K = ramp a U x n k l t b 0 ∧ u.P = measure (during a U x n k l 0) t
    rw [ramp_start,during_left]; exact hu
  have right : v.K = (F 1).K ∧ v.P = (F 1).P := by
    change v.K = ramp a U x n k l t b 1 ∧ v.P = measure (during a U x n k l 1) t
    rw [ramp_stop p.base h,during_right p.base h]; exact hv
  obtain ⟨G,g₀,g₁,g⟩ := with_ends u v F left right
  obtain ⟨D,hD⟩ := Radial.curvature (Radial.join_mem n).2
  have pd := (hD 0).1.trans (hD 0).2
  let J := later M k l
  let r := fun j : Idx M l => rate a c*a.β*2^j.2.1.val
  let Y := fun j : Idx M l => wallOp a j
  let work := fun (s : ℝ) j (z : Vec (dim M)) =>
    exp (r j)*Radial.strength (Radial.join n) ‖s • Y j z‖^2 + exp (-(r j))*‖Y j z‖^2
  let cost := fun j (z : Vec (dim M)) => D/2*‖Y j z‖^2
  refine ⟨⟨G,g₀,g₁,?_,∑ _j ∈ J, D/2*4,?_⟩⟩
  · intro z
    rw [hu.1,right.1]
    change _ ≤ ramp a U x n k l t b 1 z
    rw [ramp_eq]
    exact le_add_of_nonneg_right (extra_nn _ _ _ _ _ _)
  intro s hs
  have gibbs : Boltzmann (F s).K (F s).P :=
    ⟨(F s).prob,(F s).Z,(F s).pos,(F s).law_eq⟩
  have cen : ∀ w, (∫ z, ⟪w,z⟫ ∂(F s).P) = 0 := Mod.mean (p.during_homogeneous h n s) ht
  have each (j) (hj : j ∈ J) : Budget (F s).P (work s j) (A*exp (-(r j))) ∧
      Budget (F s).P (cost j) (D/2*4) := by
    have le : 1 ≤ r j := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ (by norm_num))
    have w := H (L := Y j) (F s).smooth gibbs cen ((p.ramp_props n k l ht b s).2.2 j hj)
      (Radial.join_mem n) hs le (p.ramp_dual hm n k ht b s j)
    exact ⟨w.1,w.2.mul (by positivity)⟩
  rw [(g s).2,(g s).1]
  refine ⟨_,_,(Budget.sum fun j hj => (each j hj).1).mono
    (activation_sum hA p.margin.beta hr hc h M),Budget.sum fun j hj => (each j hj).2,?_⟩
  intro y hy z
  rw [(g y).1]
  change ramp a U x n k l t b y z - ramp a U x n k l t b s z ≤ _
  rw [ramp,ramp,add_sub_add_left_eq_sub,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun j _ => wall_taylor (Radial.join_mem n) hD hs.1 hy.1 (r j) (Y j z)

end Orient.Vib.Mod
