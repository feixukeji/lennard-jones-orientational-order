import Order.WallRoots

noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

lemma argument_match {b : Record} {p : Period} {y : b.Space} {r : Run} {j : ℕ}
    (G : Net b p y (r.spacing j) r.a.analytic)
    (hl : 0 < r.spacing j) (hq : r.a.analytic ≤ 1/100)
    (tc : TightCoverage r.a.analytic) (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (pin : b.K.Nonempty) (ge : 1024 ≤ r.a.deepFactor)
    (d : TestType (r.a.topBit j)) (s : G.Sites) (hs : s ∈ G.wallRoots d.1.val) :
    ∃ i ∈ testsAt r j p b y, i.2.1 = d.1 ∧ ∀ z,
      ‖wallArgument r.a d.2 (G.naturalRead s z)‖ = ‖G.operator r.a i z‖ := by
  rcases s with ⟨u,a⟩
  obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_product.mp hs).1
  change G.ext.map i = u at eq
  subst u
  have hd : deep r j p b y i d.1.val := (mem_filter.mp hi).2
  have chart := G.wall_room hl hq tc fixed pin ge hd
  let X := G.naturalRead (G.ext.map i,a)
  let Y := G.naturalRead (G.root i)
  let f (z : InputVec b) := ‖wallArgument r.a d.2 (X z)‖
  let F (g : InputVec b → ℝ) : ℝ := if g = f then 1 else 0
  have aligned := aligned_wall r.a d.1.val X Y a (symmetry a false).Q
    (G.read_oriented a chart) F
  have pos : 0 < ∑ d' : Mod.Test d.1.val, F (fun z => ‖wallArgument r.a d' (Y z)‖) := by
    rw [← aligned]
    refine sum_pos' (fun _ _ => ?_) ⟨d.2,mem_univ _,?_⟩
    · unfold F
      split <;> norm_num
    change 0 < F f
    simp [F]
  obtain ⟨d',_,hne⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
  have hit : (fun z => ‖wallArgument r.a d' (Y z)‖) = f := by
    by_contra ne
    exact hne (ite_eq_right ne)
  refine ⟨(i,⟨d.1,d'⟩),mem_filter.mpr ⟨mem_univ _,hd⟩,rfl,fun z => ?_⟩
  exact congrFun hit.symm z

lemma argument_periodic {a : Params} (hb : 0 < a.b) {L m : ℕ} (i : Vib.Sites L)
    (d : TestType m) (z : Vec (Mod.dim L)) :
    ‖wallArgument a d.2 (torusPatch i z)‖ = ‖Mod.wallOp a (i,d) z‖ := by
  let u := (Mod.pack L).symm z
  have shift := Rec.Fibre.test_shift (s := 2^d.1.val) (X := torusPatch i z)
    (Y := periodic u i) (z := -u i) (one_le_pow₀ (by decide))
    (fun _ _ => sub_eq_add_neg _ _) (List.get_mem _ d.2)
  change _ = ‖Mod.wallMap a i d.1.val d.2 u‖
  rw [argument_norm,Mod.wallMap_norm hb,shift,Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div]

end Orient.Vib.Pinned.Net
