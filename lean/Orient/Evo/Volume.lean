import Orient.Evo.Limit

/-! Passing first-operation comparisons on finite periods to the plane.
Only insertions are compared across different Euclidean frames. -/
noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Evo
open Concrete
variable {η L b : ℝ} {V : Correction}

def value (V : Correction) (p : Period) (X : Cloud) := V p (Run.move p id X)
def act (f : Plane ≃ᵢ Plane) (X : Cloud) : Cloud := X.image fun a => (f a.1,a.2)

def Exhausts (V : Correction) := ∀ X, V none X =
    limUnder atTop (fun n => value V (exhaustion n) X)

def InsertComparison (η L : ℝ) (V : Correction) :=
  ∃ B : ℝ, ∀ (p q : Period), L ≤ p.L → L ≤ q.L → ∀ R : ℝ, 8*R ≤ p.L → 8*R ≤ q.L →
    ∀ (X : Cloud) (a : Plane × Bits), a ∉ X → separated none η (insert a X) →
      (∀ x ∈ insert a X, ‖x.1‖ ≤ R) → ∀ f : Plane ≃ᵢ Plane,
      |(value V p (insert a X) - value V p X) -
       (value V q (act f (insert a X)) - value V q (act f X))| ≤ B/(1+R-‖a.1‖)^4

/-- Comparison of first operations on two finite tori. The two radii can be
chosen independently; thus the cost on the second torus vanishes at infinity. -/
def FirstComparison (η L : ℝ) (V : Correction) (b : ℝ) :=
  ∀ (p q : Period), L ≤ p.L → L ≤ q.L → ∀ z R S, 8*R ≤ p.L → 8*S ≤ q.L → R ≤ S →
    ∀ k (x : Fin k → Plane) (σ : Fin k → Bits) (o : Op k),
      (∀ i, x i ∈ Metric.closedBall z R) →
      (∀ i j, i ≠ j → η < ‖x i - x j‖) →
      |mixed [o] (sector p V σ) x Finset.univ -
       mixed [o] (sector q V σ) x Finset.univ| ≤
        b/(1+R-‖x o.1-z‖)^4 + b/(1+S-‖x o.1-z‖)^4

private lemma tail (b d : ℝ) :
    Tendsto (fun R : ℝ => b/(1+R-d)^4) atTop (𝓝 0) := by
  have t : Tendsto (fun R : ℝ => 1+R-d) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ tendsto_id)
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp t)

private lemma close_insert (c : InsertComparison η L V)
    {X : Cloud} {a : Plane × Bits} (ha : a ∉ X) (hx : separated none η (insert a X))
    (f : Plane ≃ᵢ Plane) (ε : ℝ) (he : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ m ≥ N,
      dist (value V (exhaustion n) (insert a X) - value V (exhaustion n) X)
        (value V (exhaustion m) (act f (insert a X)) - value V (exhaustion m) (act f X)) < ε := by
  obtain ⟨B,h⟩ := c
  have bound : ∀ᶠ R : ℝ in atTop, ∀ x ∈ insert a X, ‖x.1‖ ≤ R :=
    (eventually_all_finset _).mpr fun _ _ => eventually_ge_atTop _
  obtain ⟨R,hR,hε⟩ := (bound.and ((tail B ‖a.1‖).eventually (gt_mem_nhds he))).exists
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((large_period L).and (large_period (8*R)))
  refine ⟨N,fun n hn m hm => ?_⟩
  rw [Real.dist_eq]
  exact (h _ _ (hN n hn).1 (hN m hm).1 R (hN n hn).2 (hN m hm).2 X a ha hx hR f).trans_lt hε

lemma value_limit (c : InsertComparison η L V) (ex : Exhausts V) (z : ∀ p, V p ∅ = 0)
    {X : Cloud} (hx : separated none η X) :
    Tendsto (fun n => value V (exhaustion n) X) atTop (𝓝 (V none X)) := by
  induction X using Finset.induction_on with
  | empty =>
    simp only [value,Run.move,Finset.image_empty,z]
    exact tendsto_const_nhds
  | @insert a X ha ih =>
    have g := ih fun u hu v hv => hx _ (Finset.mem_insert_of_mem hu) _ (Finset.mem_insert_of_mem hv)
    have d : CauchySeq fun n => value V (exhaustion n) (insert a X) - value V (exhaustion n) X := by
      apply Metric.cauchySeq_iff.mpr
      intro ε he
      have u := close_insert c ha hx (IsometryEquiv.refl _) ε he
      have e (Y : Cloud) : act (IsometryEquiv.refl _) Y = Y := Finset.image_id
      simpa only [e] using u
    obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete d
    have e : Tendsto (fun n => value V (exhaustion n) (insert a X)) atTop (𝓝 (l + V none X)) := by
      simpa only [sub_add_cancel] using hl.add g
    rw [ex,e.limUnder_eq]
    exact e

lemma invariant (c : InsertComparison η L V) (ex : Exhausts V) (z : ∀ p, V p ∅ = 0)
    {X : Cloud} (hx : separated none η X) (f : Plane ≃ᵢ Plane) :
    V none (act f X) = V none X := by
  have sep {Y : Cloud} (h : separated none η Y) : separated none η (act f Y) := by
    intro x hx y hy n
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    change η < ‖f a.1-f b.1‖
    rw [← dist_eq_norm,f.dist_eq,dist_eq_norm]
    exact h _ ha _ hb (by rintro rfl; contradiction)
  induction X using Finset.induction_on with
  | empty => simp [act]
  | @insert a X ha ih =>
    have h : separated none η X := fun u hu v hv =>
      hx _ (Finset.mem_insert_of_mem hu) _ (Finset.mem_insert_of_mem hv)
    have d := ((value_limit c ex z hx).sub (value_limit c ex z h)).dist
      ((value_limit c ex z (sep hx)).sub (value_limit c ex z (sep h)))
    have g : dist (V none (insert a X) - V none X)
        (V none (act f (insert a X)) - V none (act f X)) ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro ε he
      obtain ⟨N,u⟩ := close_insert c ha hx f ε he
      rw [zero_add]
      exact le_of_tendsto d ((eventually_ge_atTop N).mono fun n hn => (u n hn n hn).le)
    rw [ih h] at g
    exact (sub_left_inj.mp (dist_le_zero.mp g)).symm

lemma values (c : InsertComparison η L V) (ex : Exhausts V) (z : ∀ p, V p ∅ = 0) :
    Values η V := by
  intro k x σ sep A
  let X : Cloud := A.image fun i => (x i,σ i)
  have hx : separated none η X := by
    intro a ha b hb ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact sep i j (by rintro rfl; contradiction)
  simpa only [value,Run.move,X,Finset.image_image,Function.comp_def,id,sector,rep] using
    value_limit c ex z hx

lemma volume_limit (v : Values η V) (jets : UniformJets η V) (h : FirstComparison η L V b) :
    volBound η L V b := by
  intro p hp z R hR k x σ o hx sep
  have l := mixed_limit v (jets.taylor L) x σ sep [o] (by simp) Finset.univ
  let d := ‖x o.1-z‖
  let A := b/(1+R-d)^4
  have g : ∀ᶠ S in atTop,
      |mixed [o] (sector p V σ) x Finset.univ - mixed [o] (sector none V σ) x Finset.univ| ≤
        A + b/(1+S-d)^4 := by
    filter_upwards [eventually_ge_atTop R] with S hS
    apply le_of_tendsto (tendsto_const_nhds.sub l).abs
    filter_upwards [large_period L,large_period (8*S)] with n hn hn'
    exact h _ _ hp hn z R S hR hn' hS _ _ _ _ hx sep
  simpa only [add_zero] using ge_of_tendsto
    ((tendsto_const_nhds (x := A)).add (tail b d)) g

end Orient.Evo
