import Orient.Thin.Order

/-! Differentiating the random ordering: marking a rejection leaves
the probability for all remaining rejections, not a factor of one. -/
noncomputable section
open MeasureTheory Set Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical ContDiff
namespace Orient.Thin
variable {η : ℝ} {p : Period} {k : ℕ}

def chanceAt (η : ℝ) (p : Period) (A : Finset (Fin k)) (Y : Sites) :=
  ordered η p (A.card + Y.card) A Y

lemma chanceAt_eq (A : Finset (Fin k)) (Y : Sites) {x : Fin k → Plane}
    (hi : Function.Injective (p.fold ∘ x)) :
    chanceAt η p A Y x = priority η p (A.image (p.fold ∘ x)) Y := by
  rw [priority,Finset.card_image_of_injective _ hi,ordered_eq η p _ _ _ hi]; rfl

lemma chanceAt_rec (A : Finset (Fin k)) (Y : Sites) (x : Fin k → Plane) :
    (A.card + (Y.card : ℝ)) * chanceAt η p A Y x =
      (∑ i ∈ A, chanceAt η p (A.erase i) Y x) +
        ∑ y ∈ Y, (1-keep η p A y x) * chanceAt η p A (Y.erase y) x := by
  rcases Nat.eq_zero_or_pos (A.card+Y.card) with h|h
  · have ha : A = ∅ := Finset.card_eq_zero.mp (by omega)
    have hy : Y = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [ha,hy]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have he : A.card + (Y.card : ℝ) = n+1 := by exact_mod_cast hn
  rw [he,chanceAt,hn,ordered,mul_div_cancel₀ _ (by positivity)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_)
    (Finset.sum_congr rfl fun y hy => congrArg _ ?_)
  · have e : (A.erase i).card + Y.card = n := by
      rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.mpr ⟨_,hi⟩; omega
    rw [chanceAt,e]
  · have e : A.card + (Y.erase y).card = n := by
      rw [Finset.card_erase_of_mem hy]; have := Finset.card_pos.mpr ⟨_,hy⟩; omega
    rw [chanceAt,e]

def marked (η : ℝ) (p : Period) (v : Plane → ℝ) (A : Finset (Fin k)) (Y : Sites)
    (x : Fin k → Plane) :=
  ∑ y ∈ Y, v y * chanceAt η p A (Y.erase y) x

private lemma sum_distinct (Y : Sites) (f : Plane → Plane → ℝ) :
    (∑ y ∈ Y, ∑ z ∈ Y.erase y, f y z) = ∑ z ∈ Y, ∑ y ∈ Y.erase z, f y z := by
  have h (g : Plane → Plane → ℝ) :
      (∑ y ∈ Y, ∑ z ∈ Y.erase y, g y z) = (∑ y ∈ Y, ∑ z ∈ Y, g y z) - ∑ y ∈ Y, g y y := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ hy => Finset.sum_erase_eq_sub hy
  rw [h f,h (fun z y => f y z),Finset.sum_comm]

lemma marked_rec (A : Finset (Fin k)) (Y : Sites) (x : Fin k → Plane) (v : Plane → ℝ) :
    (A.card + (Y.card : ℝ)) * marked η p v A Y x =
      (∑ i ∈ A, marked η p v (A.erase i) Y x) +
        ∑ z ∈ Y, (v z * chanceAt η p A (Y.erase z) x +
          (1-keep η p A z x) * marked η p v A (Y.erase z) x) := by
  unfold marked
  rw [Finset.sum_add_distrib (s := Y),Finset.sum_comm (s := A)]
  simp_rw [Finset.mul_sum]
  rw [sum_distinct Y (fun z y => (1-keep η p A z x) *
    (v y * chanceAt η p A ((Y.erase z).erase y) x)),← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hc : ((Y.erase y).card : ℝ)+1 = Y.card := by exact_mod_cast Finset.card_erase_add_one hy
  have he : (∑ z ∈ Y.erase y, (1-keep η p A z x) *
      (v y * chanceAt η p A ((Y.erase z).erase y) x)) =
      v y * ∑ z ∈ Y.erase y, (1-keep η p A z x) *
        chanceAt η p A ((Y.erase y).erase z) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [Finset.erase_right_comm,mul_left_comm]
  rw [he,← Finset.mul_sum,← hc]
  linarith [congrArg (v y * ·) (chanceAt_rec (η := η) (p := p) A (Y.erase y) x)]

theorem chanceAt_deriv (hη : 0 < η) (hp : 4*η < p.L) {c : ℝ → Fin k → Plane}
    (hc : DifferentiableAt ℝ c 0) (hi : Function.Injective (p.fold ∘ c 0))
    {v : Plane → ℝ} (hv : ∀ (A : Finset (Fin k)) (y : Plane),
      |deriv (fun t => keep η p A y (c t)) 0| ≤ v y)
    (A : Finset (Fin k)) (Y : Sites) :
    |deriv (fun t => chanceAt η p A Y (c t)) 0| ≤ marked η p v A Y (c 0) := by
  have hd (A : Finset (Fin k)) (Y) :
      DifferentiableAt ℝ (fun t => chanceAt η p A Y (c t)) 0 :=
    ((ordered_smooth hη hp _ A Y).differentiable (by simp) _).comp 0 hc
  have hk (A : Finset (Fin k)) (y : Plane) :
      DifferentiableAt ℝ (fun t => 1-keep η p A y (c t)) 0 :=
    (differentiableAt_const _).sub (((keep_smooth hη hp A y).differentiable (by simp) _).comp 0 hc)
  suffices aux : ∀ n : ℕ, ∀ A : Finset (Fin k), ∀ Y : Sites, A.card + Y.card ≤ n →
      |deriv (fun t => chanceAt η p A Y (c t)) 0| ≤ marked η p v A Y (c 0) from aux _ A Y le_rfl
  intro n
  induction n with
  | zero =>
    intro B Z h
    have hb : B = ∅ := Finset.card_eq_zero.mp (by omega)
    have hz : Z = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hb,hz,chanceAt,ordered,marked]
  | succ n ih =>
    intro B Z h
    rcases Nat.eq_zero_or_pos (B.card+Z.card) with h0|h0
    · exact ih B Z (by omega)
    let b := (B.card : ℝ) + Z.card
    let f := fun i t => chanceAt η p (B.erase i) Z (c t)
    let g := fun y t => (1-keep η p B y (c t))*chanceAt η p B (Z.erase y) (c t)
    have hf (i) (_ : i ∈ B) : DifferentiableAt ℝ (f i) 0 := hd _ _
    have hg (y) (_ : y ∈ Z) : DifferentiableAt ℝ (g y) 0 := (hk _ _).mul (hd _ _)
    have he : (fun t => b * chanceAt η p B Z (c t)) =
        fun t => (∑ i ∈ B, f i t) + ∑ y ∈ Z, g y t := funext fun _ => chanceAt_rec _ _ _
    have hb : 0 < b := by unfold b; exact_mod_cast h0
    apply le_of_mul_le_mul_left _ hb
    rw [show b * |deriv _ _| = |b * deriv (fun t => chanceAt η p B Z (c t)) 0| from
      (by rw [abs_mul,abs_of_pos hb]),← deriv_const_mul b (hd B Z),he,
      deriv_fun_add (DifferentiableAt.fun_sum hf) (DifferentiableAt.fun_sum hg),
      deriv_fun_sum hf,deriv_fun_sum hg]
    unfold b
    rw [marked_rec]
    refine (abs_add_le _ _).trans (add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_))
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)))
    · exact ih _ _ (by rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.mpr ⟨_,hi⟩; omega)
    · have h1 : 0 ≤ chanceAt η p B (Z.erase y) (c 0) := by
        rw [chanceAt_eq _ _ hi]; exact (priority_bounds _ _ _ _).1
      have h2 := sub_nonneg.mpr (keep_bounds η p B y (c 0)).2
      unfold g
      rw [deriv_fun_mul (hk B y) (hd B _),deriv_const_sub]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_neg,abs_of_nonneg h1, abs_mul,abs_of_nonneg h2]
      refine add_le_add (mul_le_mul_of_nonneg_right (hv B y) h1)
        (mul_le_mul_of_nonneg_left (ih _ _ ?_) h2)
      rw [Finset.card_erase_of_mem hy]; have := Finset.card_pos.mpr ⟨_,hy⟩; omega

end Orient.Thin
