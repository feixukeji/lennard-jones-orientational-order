import Orient.Vib.Gra.PhysicalLists

/-! The true argument of a deep correction list lies in the region
where every relative cutoff is one. The same list at the mean is a
valid separated list for the plane correction. -/
noncomputable section
open LJ hiding phi
open Orient.Concrete Finset
namespace Orient.Vib

variable {b : Record} {p : Period} {x y : b.Space} {l u ε η : ℝ}
    {z : Plane}

lemma Root.identity (p : Period) (b : Record) (y : b.Space) :
    Root.displace p b y y = id := by
  ext1 x; unfold Root.displace; split <;> simp

lemma lift_separated (sep : separated p η (b.placed p y)) (span : η < p.L)
    {a c : Plane} (ha : a ∈ lifted b p y) (hc : c ∈ lifted b p y) (ne : a ≠ c) :
    η < ‖a-c‖ := by
  obtain ⟨i,v,rfl⟩ := Root.shifted_label ha
  obtain ⟨j,w,rfl⟩ := Root.shifted_label hc
  have m (i) : vertex b p y i ∈ b.placed p y := by
    rw [vertices_eq]
    exact mem_image_of_mem _ (mem_univ _)
  by_cases h : vertex b p y i = vertex b p y j
  · have eq : p.wrap (b.pos y i) = p.wrap (b.pos y j) := congrArg Prod.fst h
    obtain ⟨s,hs⟩ := (wrap_spec p (b.pos y i)).2
    obtain ⟨t,ht⟩ := (wrap_spec p (b.pos y j)).2
    rw [eq] at hs
    have e (z : Plane) (a b : Lattice) :
        z+p.shift a+p.shift b = z+p.shift (a+b) := by
      rw [add_assoc,Period.shift,Period.shift,Period.shift,triPoint_add,map_add]
    rw [ht,hs,e,e] at ne ⊢
    rw [add_sub_add_left_eq_sub]
    exact span.trans_le (Root.period_gap (fun h => ne (by rw [h])))
  have t := sep_le_wrap p (b.pos y i+p.shift v) (b.pos y j+p.shift w)
  rw [wrap_add,wrap_add] at t
  exact (sep _ (m i) _ (m j) h).trans_le t

namespace DiscChart
variable (c : DiscChart (p.lift (points (b.placed p y))) z l u)
    (Q : Plane ≃ₗᵢ[ℝ] Plane) {r : ℝ}

def reference := c.patch id Q
def changeAt (x : b.Space) := c.patch (Root.displace p b y x) Q-c.reference Q

lemma reference_apart (sep : separated p η (b.placed p y)) (span : η < p.L)
    (hr : r ≤ 9/10*u) (hu : 0 < u) :
    Apart η (c.reference Q) (insert 0 (offsets r)) :=
  c.patch_apart _ Q r hr hu fun _ ha _ hb ne => lift_separated sep span ha.1 hb.1 ne

lemma displacement_bound (card : (b.placed p y).card = b.fixed+b.free)
    (rel : b.rel p ε y x) (hr : r ≤ 9/10*u) (hu : 0 < u)
    (i) (hi : i ∈ insert 0 (offsets r)) (j) (hj : j ∈ insert 0 (offsets r)) :
    ‖c.changeAt Q x i-c.changeAt Q x j‖ ≤ ε*‖c.reference Q i-c.reference Q j‖ := by
  have mem (a) (h : a ∈ insert 0 (offsets r)) : c.atIndex a ∈ lifted b p y := by
    apply Set.mem_of_mem_inter_left
      (c.image (a := a) (by
        rcases mem_insert.mp h with rfl|ha
        · rw [triPoint_zero,norm_zero]; positivity
        exact ((offsets_iff _ _).mp ha).2.trans hr)).1
  simp only [changeAt,reference,patch,Pi.sub_apply,id_eq,← map_sub,
    LinearIsometryEquiv.norm_map,sub_sub_sub_cancel_right]
  have h := Root.displace_bound card rel (mem i hi) (mem j hj)
  convert h using 2
  abel

lemma shield_one {a : Params} (m : Margin a l) (span : a.η < p.L)
    (sep : separated p a.η (b.placed p y)) (card : (b.placed p y).card = b.fixed+b.free)
    (rel : b.rel p a.pairTol y x) (hr : r ≤ 9/10*u) (hu : 0 < u) :
    shield a (offsets r) (c.reference Q) (Real.sqrt a.β • c.changeAt Q x) = 1 := by
  refine full_shield _ m.beta m.tol ?_ (c.displacement_bound Q card rel hr hu)
  exact fun i hi j hj ne => m.eta.trans (c.reference_apart Q sep span hr hu i hi j hj ne)

end DiscChart

lemma phi_blank (r : Run) (j : ℕ) (V : Finset Lattice) (k : ℕ) (z : Patch) :
    phi (r.zeroBit j) V k z = phi (r.U j) V k z := by
  have e : rootDiff (r.zeroBit j) z = rootDiff (r.U j) z := by
    funext S
    simp only [rootDiff,listed,Run.zeroBit,image_insert,image_image,Function.comp_def]
  simp only [phi,insertion_eq,integrand,e]

def extendedList (a : Params) (U : Correction) (V : Finset Lattice) (k : ℕ) (z q : Patch) :=
  let f := fun t : ℝ => phi U V k (z + t • q)
  let h := (Real.sqrt a.β)⁻¹
  f 0 + h*deriv f 0 - shield a V z q * f h

lemma extended_ideal (a : Params) (U : Correction) (l : ℝ) (k : ℕ) (q : Patch) :
    extendedList a U (offsets (listRadius a * 2^k)) k (triPoint l) q = remainder a U l k q :=
  rfl

theorem DiscChart.physical_remainder {a : Params} (m : Margin a l) (span : a.η < p.L)
    (sep : separated p a.η (b.placed p y)) (card : (b.placed p y).card = b.fixed+b.free)
    (rel : b.rel p a.pairTol y x) {r : ℝ} (hr : r ≤ 9/10*u) (hu : 0 < u)
    (c : DiscChart (p.lift (points (b.placed p y))) z l u)
    (Q : Plane ≃ₗᵢ[ℝ] Plane) (U : Correction) (k : ℕ) :
    let Z := c.reference Q
    let q := Real.sqrt a.β • c.changeAt Q x
    let V := offsets r
    extendedList a U V k Z q = phi U V k Z +
      (Real.sqrt a.β)⁻¹ * deriv (fun t : ℝ => phi U V k (Z+t • q)) 0 -
      phi U V k (c.patch (Root.displace p b y x) Q) := by
  dsimp only [extendedList]
  rw [c.shield_one Q m span sep card rel hr hu,inv_smul_smul₀ (Real.sqrt_pos.mpr m.beta).ne',
    zero_smul,add_zero,one_mul,changeAt,add_sub_cancel]

end Orient.Vib
