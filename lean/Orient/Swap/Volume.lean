import Orient.Swap.Decay

/-! From the one-operation volume comparison to a localized finite
increment on a torus, before dilation and convolution. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {p : Period} {z : Plane} {η L b R r : ℝ} {U : Correction}
  {X C A F : Cloud} {x : Plane × Bits}

lemma wrap_shift {y : Plane} (hy : y ∈ p.domain) (v : Lattice) :
    p.wrap (y-p.shift v) = y := by
  have e : y-p.shift v = y+p.shift (0-v) := by
    rw [shift_sub,shift_zero]; abel
  have ex : ∃ t ∈ p.domain, ∃ w, y-p.shift v = t+p.shift w := ⟨y,hy,_,e⟩
  rw [Period.wrap,dite_eq_left ex]
  obtain ⟨w,hw⟩ := ex.choose_spec.2
  have h := hw.symm.trans e
  have h' : ex.choose = y + p.shift (0-v-w) := by
    rw [shift_sub]
    exact (eq_sub_iff_add_eq.mpr h).trans (by abel)
  exact period_unique ex.choose_spec.1 hy h'

def up (p : Period) (z : Plane) (X : Cloud) := X.image fun x => (liftAt p z x.1,x.2)

lemma down_up (h : ∀ x ∈ X, x.1 ∈ p.domain) : Run.move p id (up p z X) = X := by
  rw [Run.move,up,Finset.image_image]
  refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
  intro x hx
  exact Prod.ext (wrap_shift (h _ hx) _) rfl

lemma volume_one (hv : volBound η L U b) (hp : L ≤ p.L) (hr : 8*r ≤ p.L)
    (hs : separated none η X) (hx : x ∈ X) (h : ∀ u ∈ X, u.1 ∈ Metric.closedBall z r) :
    |(U p (Run.move p id X) - U p (Run.move p id (X.erase x))) -
      (U none X - U none (X.erase x))| ≤ b / (1+r-‖x.1-z‖)^4 := by
  let e := X.equivFin.symm
  let f := fun i => (e i).val
  let y := fun i => (f i).1
  let σ := fun i => (f i).2
  let i := e.symm ⟨x,hx⟩
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have eq : Finset.univ.image f = X := by
    ext w
    rw [Finset.mem_image]
    exact ⟨fun ⟨v,_,k⟩ => k ▸ (e v).property,
      fun k => ⟨e.symm ⟨w,k⟩,Finset.mem_univ _,by simp [f]⟩⟩
  have hi : f i = x := by simp [f,i]
  have g := hv p hp z r hr X.card y σ (i,none) (fun k => h _ (e k).property)
    fun u v n => hs _ (e u).property _ (e v).property (inj.ne n)
  have ev (B) : sector p U σ y B = U p (Run.move p id (B.image f)) := by
    rw [Run.move,Finset.image_image]
    rfl
  have en (B) : sector none U σ y B = U none (B.image f) := rfl
  simpa only [mixed,ev,en,Finset.image_erase inj,eq,hi,show y i = x.1 from congrArg Prod.fst hi]
    using g

lemma volume_increment (hv : volBound η L U b) (hb : 0 ≤ b) (hp : L ≤ p.L)
    (hr : 8*r ≤ p.L) (hR : 0 < R) (hs : separated none η (A ∪ C))
    (ha : Disjoint A C) (h : ∀ u ∈ A ∪ C, u.1 ∈ Metric.closedBall z r)
    (near : ∀ u ∈ A, ‖u.1-z‖ ≤ r-R) :
    |(U p (Run.move p id (A ∪ C)) - U p (Run.move p id C)) -
      (U none (A ∪ C) - U none C)| ≤ A.card * (b / R^4) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [Finset.insert_union] at hs h ⊢
    have xC := Finset.disjoint_left.mp ha (Finset.mem_insert_self _ _)
    have sub := Finset.subset_insert x (A ∪ C)
    have step := ih (fun _ u _ v => hs _ (sub u) _ (sub v))
      (ha.mono_left (Finset.subset_insert _ _)) (fun _ u => h _ (sub u))
      (fun _ u => near _ (Finset.mem_insert_of_mem u))
    have one := volume_one hv hp hr hs (Finset.mem_insert_self x _) h
    rw [Finset.erase_insert (by simp [xC,hx])] at one
    have l : R ≤ 1+r-‖x.1-z‖ := by linarith [near x (Finset.mem_insert_self _ _)]
    have bound := one.trans (div_le_div_of_nonneg_left hb (by positivity)
      (pow_le_pow_left₀ hR.le l 4))
    rw [Finset.card_insert_of_notMem hx,Nat.cast_succ,add_mul,one_mul]
    refine (le_of_eq ?_).trans ((abs_add_le _ _).trans (add_le_add step bound))
    congr 1
    ring

lemma up_disjoint (hc : ∀ u ∈ A ∪ C, u.1 ∈ p.domain) (ha : Disjoint A C) :
    Disjoint (up p z A) (up p z C) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  let w := (p.wrap x.1,x.2)
  have a : w ∈ Run.move p id (up p z A) := Finset.mem_image.mpr ⟨_,hx,rfl⟩
  have c : w ∈ Run.move p id (up p z C) := Finset.mem_image.mpr ⟨_,hy,rfl⟩
  rw [down_up (fun _ h => hc _ (Finset.mem_union_left _ h))] at a
  rw [down_up (fun _ h => hc _ (Finset.mem_union_right _ h))] at c
  exact Finset.disjoint_left.mp ha a c

lemma localized_correction (sm : small η L b U) (hb : 0 ≤ b) (hp : L ≤ p.L)
    (hr : 8*r ≤ p.L) (hη : 0 < η) (hR : η ≤ R) (hs : separated p η (A ∪ (C ∪ F)))
    (hc : ∀ u ∈ A ∪ (C ∪ F), u.1 ∈ p.domain)
    (hd : Disjoint C F) (ha : Disjoint A (C ∪ F))
    (inside : ∀ x ∈ up p z (A ∪ C), x.1 ∈ Metric.closedBall z r)
    (near : ∀ x ∈ up p z A, ‖x.1-z‖ ≤ r-R)
    (far : ∀ x ∈ A, ∀ y ∈ F, R ≤ sepDist p y.1 x.1) :
    |(U p (A ∪ (C ∪ F)) - U p (C ∪ F)) - (U none (up p z (A ∪ C)) - U none (up p z C))| ≤
      A.card * (4*b*(2 / (η^2*(R-η/2)^4)) + b/R^4) := by
  have v : ValidCloud p η (A ∪ (C ∪ F)) :=
    ⟨hs,fun _ h => wrap_id (hc _ h)⟩
  have discard := omit_far sm hb (fun _ e => by cases e; exact hp) hη hR v hd ha far
  have sub : A ∪ C ⊆ A ∪ (C ∪ F) :=
    Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left
  have central := fun u h => hc u (sub h)
  have sep : separated none η (up p z (A ∪ C)) := up_sep (v.mono sub).1 z
  have split : up p z (A ∪ C) = up p z A ∪ up p z C := Finset.image_union ..
  rw [split] at sep inside
  have vol := volume_increment sm.2.1 hb hp hr (hη.trans_le hR) sep
    (up_disjoint central (ha.mono_right Finset.subset_union_left)) inside near
  rw [← split,down_up central,down_up (fun _ h => central _ (Finset.mem_union_right _ h))] at vol
  have count : ((up p z A).card:ℝ) ≤ A.card := Nat.cast_le.mpr Finset.card_image_le
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add discard
    (vol.trans (mul_le_mul_of_nonneg_right count (by positivity))))

end Orient.Swap
