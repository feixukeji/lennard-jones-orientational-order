import Orient.Swap.Images

/-! Separating the zeroth image from the remote images. -/
noncomputable section
open Set LJ LJ.Local Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {η R : ℝ} {p : Period} {X : Cloud} {z : Plane}

lemma row_far (w : Window) (hη : 0 < η) (hr : η ≤ R) (hs : separated p η X)
    (hl : η ≤ p.L) (x : Plane) (far : ∀ y ∈ X, R ≤ sepDist p y.1 x) :
    |row w p x X| ≤ pairTail w η R := by
  let f := fun i : X × Lattice => Gen.V w.m w.n ‖imagePos p i - x‖
  obtain ⟨sm,b⟩ := image_sum w hη hr (imagePos p) (image_sep hs hl) x f (fun i _ =>
    ⟨(far _ i.1.property).trans (by rw [imagePos,add_sub_right_comm]; exact sep_le ..),rfl⟩)
  rw [sm.tsum_prod,tsum_fintype] at b
  rw [row,← X.sum_attach]
  exact b

def direct (w : Window) (x : Plane) (X : Cloud) :=
  ∑ y ∈ X, Gen.V w.m w.n ‖x-y.1‖

lemma row_near (w : Window) (hη : 0 < η) (hr : η ≤ R) (hs : separated p η X)
    (hl : η ≤ p.L) (x : Plane) (near : ∀ y ∈ X, ‖y.1-x‖ ≤ p.L-R) :
    |row w p x X - direct w x X| ≤ pairTail w η R := by
  let f := fun i : X × Lattice =>
    if i.2 = 0 then 0 else Gen.V w.m w.n ‖imagePos p i - x‖
  have away (i : X × Lattice) (h : f i ≠ 0) :
      R ≤ ‖imagePos p i-x‖ ∧ f i = Gen.V w.m w.n ‖imagePos p i-x‖ := by
    have ne : i.2 ≠ 0 := fun e => h (ite_eq_left e)
    refine ⟨?_,ite_eq_right ne⟩
    have l := norm_sub_le (imagePos p i-x) (i.1.val.1-x)
    rw [sub_sub_sub_cancel_right,imagePos,add_sub_cancel_left] at l
    unfold imagePos
    linarith [shift_large p ne,near _ i.1.property]
  obtain ⟨sm,b⟩ := image_sum w hη hr (imagePos p) (image_sep hs hl) x f away
  have expr (y : X) : (∑' v, f (y,v)) =
      potential w p x y.val.1 - Gen.V w.m w.n ‖x-y.val.1‖ := by
    let g := fun v : Lattice => if v = 0 then Gen.V w.m w.n ‖x-y.val.1‖ else 0
    have hg : Summable g := summable_of_ne_finset_zero (s := {0}) fun v hv =>
      ite_eq_right (by simpa using hv)
    have eq : ∑' v, g v = Gen.V w.m w.n ‖x-y.val.1‖ := by
      rw [tsum_eq_single 0 (fun i hi => ite_eq_right hi)]
      simp
    rw [eq_sub_iff_add_eq,← eq,← (sm.prod_factor y).tsum_add hg]
    refine tsum_congr fun v => ?_
    by_cases hv : v = 0
    · simp [hv,f,g,shift_zero,norm_sub_rev x]
    simp [f,g,hv,imagePos]
  rw [sm.tsum_prod,tsum_fintype] at b
  simp_rw [expr] at b
  rw [row,direct,← Finset.sum_sub_distrib,← X.sum_attach]
  exact b

lemma up_inj (hc : ∀ x ∈ X, x.1 ∈ p.domain) :
    InjOn (fun x : Plane × Bits => (liftAt p z x.1,x.2)) ↑X := by
  intro x hx y hy e
  have h : liftAt p z x.1 = liftAt p z y.1 := congrArg Prod.fst e
  have a : p.wrap (liftAt p z x.1) = x.1 := wrap_shift (hc x hx) _
  have b : p.wrap (liftAt p z y.1) = y.1 := wrap_shift (hc y hy) _
  exact Prod.ext (a.symm.trans ((congrArg p.wrap h).trans b)) (Prod.mk.inj e).2

lemma up_period_sep (hs : separated p η X) (z : Plane) :
    separated p η (up p z X) := by
  intro i hi j hj ne
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
  have h := hs x hx y hy (fun e => ne (by rw [e]))
  let idx (x : Plane) :=
    let d := (rotP p.angle).symm (x-z)
    (⌊(d 0 - d 1 / Real.sqrt 3)/p.L + 1/2⌋, ⌊2*d 1/Real.sqrt 3/p.L + 1/2⌋)
  refine h.trans_le (le_ciInf fun v => ?_)
  change sepDist p x.1 y.1 ≤ ‖x.1-p.shift (idx x.1) - (y.1-p.shift (idx y.1)) + p.shift v‖
  refine (sep_le p _ _ (idx y.1-idx x.1+v)).trans_eq ?_
  rw [shift_add,shift_sub]
  congr 1
  abel

lemma up_row (w : Window) (x z : Plane) (hc : ∀ u ∈ X, u.1 ∈ p.domain) :
    row w p (liftAt p z x) (up p z X) = row w p x X := by
  rw [row,up,Finset.sum_image (up_inj hc)]
  exact Finset.sum_congr rfl fun y _ => potential_shift w p x y.1 _ _

def interaction (f : Plane → Plane → ℝ) (X Y : Cloud) :=
  ∑ x ∈ X, ∑ y ∈ Y, f x.1 y.1

lemma interaction_sub (f : Plane → Plane → ℝ) (sym : ∀ x y, f x y = f y x)
    {A C : Cloud} (hd : Disjoint A C) :
    interaction f (A ∪ C) (A ∪ C) - interaction f C C =
      interaction f A A + 2 * interaction f A C := by
  have sw : interaction f C A = interaction f A C := by
    unfold interaction
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sym _ _
  unfold interaction at *
  simp only [Finset.sum_union hd,Finset.sum_add_distrib]
  linarith

def plainPair (w : Window) (x y : Plane) := Gen.V w.m w.n ‖x-y‖

lemma plain_sym (w : Window) (x y : Plane) : plainPair w x y = plainPair w y x := by
  rw [plainPair,plainPair,norm_sub_rev]

lemma plane_eq (a : Params) (U : Correction) (X : Cloud) :
    planeH a U X = -a.β/2*interaction (plainPair a.w) X X + U none X := by
  unfold planeH interaction
  congr 2
  refine Finset.sum_congr rfl fun x hx => ?_
  have h := Finset.sum_erase_add _ (fun y => plainPair a.w x.1 y.1) hx
  simpa only [plainPair,sub_self,norm_zero,V_zero,add_zero] using h

set_option maxHeartbeats 650000 in
lemma interaction_near (w : Window) (hη : 0 < η) (hr : η ≤ R)
    (hs : separated p η X) (hl : η ≤ p.L)
    {A : Cloud} (ha : ∀ u ∈ A, u.1 ∈ p.domain) (hc : ∀ u ∈ X, u.1 ∈ p.domain)
    (near : ∀ x ∈ up p z A, ∀ y ∈ up p z X, ‖y.1-x.1‖ ≤ p.L-R) :
    |interaction (potential w p) A X - interaction (plainPair w) (up p z A) (up p z X)| ≤
      A.card * pairTail w η R := by
  change |(∑ x ∈ A, row w p x.1 X) - ∑ x ∈ up p z A, direct w x.1 (up p z X)| ≤ _
  rw [up,Finset.sum_image (up_inj (z := z) ha),← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => pairTail w η R) fun x hx => ?_).trans_eq (by simp))
  have h := row_near w hη hr (up_period_sep hs z) hl (liftAt p z x.1)
    (near (liftAt p z x.1,x.2) (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
  rw [up_row w _ _ hc] at h
  exact h

end Orient.Swap
