import Order.PushCommon

noncomputable section
open LJ Real Set MeasureTheory
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

def jumpTerm (r : Run) (j : ℕ) (p : Period) (t : ℝ) (f : Fn) (z : Plane)
    (C A D : Cloud) (v : Patch) :=
  let ν : Channel := (z,C,v)
  ENNReal.ofReal (r.a.κ*r.a.β) * current r j p t (C ∪ A) *
    (ENNReal.ofReal (r.old j p ν A * r.cutoff j (r.Zn j p ν)) *
       (refillDensity r j p ν D * f (C ∪ D)))

def jumpDensity (r : Run) (j : ℕ) (p : Period) (t : ℝ) (f : Fn) (z : Plane)
    (C A D : Cloud) := ∑' v : r.labels j C, jumpTerm r j p t f z C A D v.val

variable {r : Run} {j : ℕ} {p : Period} {t : ℝ} {f : Fn} {z : Plane} {C A D : Cloud}
  {α : Type} [MeasurableSpace α]

lemma Stage.jump_meas (h : Stage r j p) (ht : t ∈ unitTime) (m : Borel f)
    {s : α → Plane} {X Y Z : α → Cloud} {v : α → Patch}
    (ms : Measurable s) (x : Many X) (y : Many Y) (d : Many Z) (u : Measurable v) :
    Measurable fun i => jumpTerm r j p t f (s i) (X i) (Y i) (Z i) (v i) :=
  ((h.current_meas t ht _ (x.union y)).const_mul _).mul
    (((h.kernel.old _ ms x u y).mul (h.kernel.cutoff_meas ms x u)).ennreal_ofReal.mul
      ((h.kernel.refill _ ms x u d).mul (m _ (x.union d))))

private lemma integral_labels {ι : Type} [Finite ι] {F : ι → Fn} (k : ℕ) (p : Period)
    (h : ∀ i, Borel (F i)) :
    integrate k p.domain (fun X => ∑' i, F i X) = ∑' i, integrate k p.domain (F i) := by
  let _ := Fintype.ofFinite ι
  have b : Borel fun X => ∑' i, F i X :=
    fun _ _ _ m => Measurable.tsum fun i => h i _ m
  rw [← reference_apply b,lintegral_tsum (fun i => (h i _ draw_many).aemeasurable)]
  exact tsum_congr fun i => reference_apply (h i) _ _

lemma Stage.by_label (h : Stage r j p) (ht : t ∈ unitTime) (m : Borel f)
    {X Y : Cloud → Cloud} (x : ∀ (δ : Type) [MeasurableSpace δ] {W : δ → Cloud},
      Many W → Many (X ∘ W)) (y : ∀ (δ : Type) [MeasurableSpace δ] {W : δ → Cloud},
      Many W → Many (Y ∘ W)) :
    integrate (r.a.topBit j+1) p.domain (fun T => jumpDensity r j p t f z C (X T) (Y T)) =
      ∑' v : r.labels j C, integrate (r.a.topBit j+1) p.domain
        (fun T => jumpTerm r j p t f z C (X T) (Y T) v.val) := by
  have := labels_finite r j C
  refine integral_labels (F := fun v : r.labels j C =>
    fun T => jumpTerm r j p t f z C (X T) (Y T) v.val) _ _ ?_
  exact fun v _ _ _ n => h.jump_meas ht m measurable_const (Many.const C)
    (x _ n) (y _ n) measurable_const

variable {a : Params} {U : Correction}

lemma refill_domain (a : Params) (U : Correction) (j : ℕ) (p : Period) (ν : Channel) (f : Fn) :
    let r := run a U
    integrate (a.topBit j+1) p.domain (fun D => refillDensity r j p ν D * f D) =
      integrate (a.topBit j+1) (r.polygon j p ν) (fun D => refillDensity r j p ν D * f D) := by
  intro r
  have inside (D) (ne : r.refill j p ν D ≠ 0) : ∀ x ∈ D, x.1 ∈ r.polygon j p ν :=
    (Swap.refill_admissible (a := a) (U := U) (lt_of_le_of_ne (le_max_left _ _) ne.symm)).2
  apply le_antisymm
  · apply Swap.mass_cut
    intro D
    split
    · exact le_rfl
    next out =>
      have zero : r.refill j p ν D = 0 := by_contra fun ne => out (inside D ne)
      simp [refillDensity,zero]
  apply Swap.mass_cut
  intro D
  split
  · exact le_rfl
  next out =>
    have zero : r.refill j p ν D = 0 := by_contra fun ne =>
      out (fun x hx => (inside D ne x hx).1)
    simp [refillDensity,zero]

lemma outgoing_moves (h : Stage (run a U) j p) (ht : t ∈ unitTime) (m : Borel f)
    (z : Plane) (C A : Cloud) :
    let r := run a U
    integrate (a.topBit j+1) p.domain (jumpDensity r j p t f z C A) =
      ENNReal.ofReal (a.κ*a.β) * current r j p t (C ∪ A) * moves r j p f z C A := by
  intro r
  refine (h.by_label ht m (z := z) (C := C) (X := fun _ => A) (Y := id)
    (fun _ _ _ _ => Many.const A) (fun _ _ _ g => g)).trans ?_
  rw [moves,← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  let ν : Channel := (z,C,v.val)
  unfold jumpTerm
  dsimp only
  rw [integrate_const_mul _ _ _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cur_ne_top _ _ _ _ _)),
    integrate_const_mul _ _ _ _ ENNReal.ofReal_ne_top]
  exact congrArg (fun x => ENNReal.ofReal (a.κ*a.β) * current r j p t (C ∪ A) *
    (ENNReal.ofReal (r.old j p ν A * r.cutoff j (r.Zn j p ν)) * x))
    (refill_domain a U j p ν (fun D => f (C ∪ D)))

end Orient.Evo.Dyn
