import Order.SeamOutput
import Order.StripBuffer

noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical ENNReal
namespace Orient.Swap.Str
open Concrete

private lemma ideal_rows {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel}
    {y : Seam} (hy : y ∈ (run a U).seams j p ν)
    (old : y.oldCore = false) (per : y.periodic = true)
    (i : Vib.Sites (a.M j)) (k : ℕ) (hk : k ≤ a.topBit j) :
    ∀ z ∈ scaled a (periodic (Run.periodField (a.M j) y.field) i) 0 k, z < 1 := by
  let r := run a U
  have fin := hy.2.2
  simp only [per, old, Bool.false_eq_true, ↓reduceIte] at fin
  change convexEnergy a (r.zeroBit j) (a.topBit j) (r.spacing j) (a.M j)
    (Run.periodField (a.M j) y.field) ≠ ⊤ at fin
  rw [convexEnergy, ENNReal.add_ne_top] at fin
  exact list_strict (ENNReal.sum_ne_top.mp (ENNReal.sum_ne_top.mp fin.2 i (mem_univ i))
    k (mem_range.mpr (Nat.lt_succ_of_le hk)))

private lemma test_radius {a : Params} {j k : ℕ} {l : ℝ} (s : BandSize a j l)
    (hk : k ≤ a.topBit j) {u : Lattice} (hu : hex u ≤ 4*2^k) :
    8*rad u ≤ a.R j := by
  have r : rad u ≤ 4*2^k := (le_max_left _ _).trans hu
  have small : 32*2^k ≤ a.R j :=
    (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by decide : 0 < 2) hk)).trans s.active
  omega

private lemma last_square {R : ℕ} {v : Lattice} (hv : rad v < 6*R) :
    v ∈ Concrete.square (100*R) := by
  simp only [Concrete.square, mem_product, mem_Ico, rad] at hv ⊢
  omega

-- Up to the outer edge of the middle region, every entry of the test
-- is read without crossing a period boundary.
private lemma local_row {a : Params} {j k : ℕ} {l : ℝ} (s : BandSize a j l)
    (hk : k ≤ a.topBit j) (i : Vib.Sites (a.M j)) (hi : 4*rad (siteLabel i) < 19*a.R j)
    (Z : Patch) :
    scaled a (periodic (Run.periodField (a.M j) Z) i) 0 k = scaled a Z (siteLabel i) k := by
  have hm : 0 < a.M j := by have := s.big; unfold Params.M; omega
  apply scaled_congr
  intro u hu
  have room : siteLabel i + u ∈ Concrete.square (a.M j) := by
    apply last_square
    have := test_radius s hk hu
    exact (Rec.rad_sum _ _).trans_lt (by omega)
  rw [zero_add, Vib.FinVol.reindex hm]
  exact congrArg Z (period_label hm room)

theorem inner_strict {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel}
    {y : Seam} {Z : Patch}
    (s : BandSize a j ((run a U).spacing j)) (hy : y ∈ (run a U).seams j p ν)
    (old : y.oldCore = false) (per : y.periodic = true)
    (inner : ∀ v, rad v < 2*a.R j → Z v = y.field v) :
    ∀ v, 2*rad v < 3*a.R j → ∀ k ≤ a.topBit j, ∀ z ∈ scaled a Z v k, z < 1 := by
  intro v hv k hk
  have same : scaled a Z v k = scaled a y.field v k := by
    apply scaled_congr
    intro u hu
    have := test_radius s hk hu
    exact inner _ ((Rec.rad_sum _ _).trans_lt (by omega))
  rw [same]
  have mem : v ∈ Concrete.square (a.M j) := last_square (by omega)
  rw [← labels_square] at mem
  obtain ⟨i, _, rfl⟩ := mem_image.mp mem
  rw [← local_row s hk i (by omega) y.field]
  exact ideal_rows hy old per i k hk

-- At a wrapped site, reverse the translation. If its label were in the
-- inner part of the square, the reverse step could not wrap.
private lemma outer_label {R : ℕ} (hm : 0 < 100*R) (i : Vib.Sites (100*R))
    (hi : 19*R ≤ 4*rad (siteLabel i)) {u : Lattice} (hu : 8*rad u ≤ R) :
    9*R ≤ 2*rad (siteLabel (Vib.FinVol.translation hm u i)) := by
  let b := Vib.FinVol.translation hm u i
  change 9*R ≤ 2*rad (siteLabel b)
  by_contra! close
  have delta := Rec.rad_sum (siteLabel b) (-u)
  rw [show rad (-u) = rad u by simp [rad]] at delta
  have room : siteLabel b + -u ∈ Concrete.square (100*R) :=
    last_square (by omega)
  have undo : Vib.FinVol.translation hm (-u) b = i := by
    change (Vib.torus hm 0).tr (-u) ((Vib.torus hm 0).tr u i) = i
    rw [← Vib.Crystal.shift, add_neg_cancel, Vib.Crystal.zero]
  have e := period_label hm room
  rw [undo] at e
  rw [e] at hi
  omega

private lemma outer_row {a : Params} {j k : ℕ} {l : ℝ} {Z Y : Patch}
    (s : BandSize a j l) (hk : k ≤ a.topBit j) (i : Vib.Sites (a.M j))
    (hi : 19*a.R j ≤ 4*rad (siteLabel i))
    (outer : ∀ v, 9*a.R j ≤ 2*rad v → Z v = Y v) :
    scaled a (periodic (Run.periodField (a.M j) Z) i) 0 k =
      scaled a (periodic (Run.periodField (a.M j) Y) i) 0 k := by
  have hm : 0 < a.M j := by have := s.big; unfold Params.M; omega
  apply scaled_congr
  intro u hu
  rw [zero_add, Vib.FinVol.reindex hm, Vib.FinVol.reindex hm]
  exact outer _ (outer_label hm i hi (test_radius s hk hu))

private lemma finite_walls {zs : List ℝ} (pass : ∀ z ∈ zs, z < 1) :
    (zs.map wall).sum ≠ ⊤ := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons, List.sum_cons, ENNReal.add_ne_top]
    exact ⟨wall_good.mpr (pass z (List.mem_cons_self ..)),
      ih (fun t ht => pass t (List.mem_cons_of_mem _ ht))⟩

private lemma last_energy {a : Params} {U : Correction} {j : ℕ} {p : Period} {ν : Channel}
    {y : Seam} {Z : Patch} (s : BandSize a j ((run a U).spacing j))
    (hy : y ∈ (run a U).seams j p ν) (old : y.oldCore = false) (per : y.periodic = true)
    (inner : ∀ v, rad v < 2*a.R j → Z v = y.field v)
    (outer : ∀ v, 9*a.R j ≤ 2*rad v → Z v = y.field v) (mid : middleStrict a j Z) :
    let r := run a U
    convexEnergy a (r.zeroBit j) (a.topBit j) (r.spacing j) (a.M j)
      (Run.periodField (a.M j) Z) ≠ ⊤ := by
  intro r
  rw [convexEnergy, ENNReal.add_ne_top]
  refine ⟨ENNReal.ofReal_ne_top, ENNReal.sum_ne_top.mpr fun i _ =>
    ENNReal.sum_ne_top.mpr fun k hk => finite_walls ?_⟩
  have level := Nat.le_of_lt_succ (mem_range.mp hk)
  rcases lt_or_ge (4*rad (siteLabel i)) (19*a.R j) with near|far
  · rw [local_row s level i near Z]
    rcases lt_or_ge (2*rad (siteLabel i)) (3*a.R j) with low|high
    · exact inner_strict s hy old per inner _ low k level
    exact mid _ ⟨high,near⟩ k level
  rw [outer_row s level i far outer]
  exact ideal_rows hy old per i k level

private lemma last_positions {r : Run} {j : ℕ} {p q : Period} {ν : Channel}
    (hb : 0 < r.a.β) (ang : q.angle = angle (r.a.R j) p ν) (Z : Patch) :
    let u := Run.periodField (r.a.M j) Z
    ∃ x, (outputSeam r j p q ν false true ∅ Z).physical =
      Evo.physical q (Evo.Low.placeField r j q u x) := by
  intro u
  let b : Lattice := ((r.a.M j/2:ℕ),(r.a.M j/2:ℕ))
  let x := √r.a.β • ((rotP q.angle).symm (centre (r.a.R j) p ν) - triPoint (r.spacing j) b)
  have at_label (i : Evo.Index r j) :
      physical r.a j (r.spacing j) p ν Z (siteLabel i) = Evo.Low.placeField r j q u x i := by
    rw [physical, motion, ← ang, show Z (siteLabel i) = u i from rfl,
      show siteLabel i = Evo.Low.repIdx i-b from rfl, ← triPoint_sub,
      Evo.Low.placeField, Evo.positions, Evo.nominal]
    simp only [x, Evo.Low.repIdx, map_add, map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply,
      smul_add, inv_smul_smul₀ (Real.sqrt_pos.mpr hb).ne']
    abel
  have labels : supplied (r.a.R j) false true = Concrete.square (r.a.M j) := by
    simp [supplied, Params.M]
  refine ⟨x, ?_⟩
  simp only [outputSeam, ↓reduceIte, labels, ← labels_square, End.down, Run.move, End.sites,
    image_empty, union_empty, image_image, id_eq, Evo.physical]
  exact image_congr fun i _ => Prod.ext (congrArg q.wrap (at_label i)) rfl

theorem last_complete {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    {y : Seam} {Z : Patch} (c : End.Context a U j p q ν)
    (sm : Evo.Low.Small a) (fine : Evo.Low.Fine a)
    (hy : y ∈ (run a U).seams j p ν) (old : y.oldCore = false) (per : y.periodic = true)
    (inner : ∀ v, rad v < 2*a.R j → Z v = y.field v)
    (outer : ∀ v, 9*a.R j ≤ 2*rad v → Z v = y.field v)
    (fit : fitField a j ((run a U).spacing j) false true Z)
    (mid : middleStrict a j Z) :
    let r := run a U
    let e := outputSeam r j p q ν false true ∅ Z
    e ∈ r.seams j p ν ∧
      r.complete j (r.spacing j) (a.M j) (Run.periodField (a.M j) Z) ≠ ⊤ := by
  intro r e
  -- The periodic edge bound normally derived using Fine is already part of fit.
  let _ := fine
  have fin := last_energy c.toBandSize hy old per inner outer mid
  have hm : 0 < a.M j := Nat.mul_pos (by decide) c.Rpos
  let inst : NeZero (r.a.M j) := ⟨hm.ne'⟩
  let _ : NeZero (a.M j) := inst
  have hb : 0 < a.b := c.valid.2.2.2.2.2.2.2.1
  have edge := Evo.Low.edges hb c.cold.1 fin
  have count : e.physical.card = (supplied (a.R j) false true).card := by
    obtain ⟨x, eq⟩ := last_positions (r := r) (j := j) (p := p) (q := q) (ν := ν)
      c.cold.1 c.angle_eq Z
    change e.physical = _ at eq
    rw [eq, complete_count]
    exact (Evo.Low.seam_support (r := r) c.valid c.cold sm c.spaced c.ref edge x).2.2
  have tor : torus a j (r.spacing j) p ν = q :=
    torus_eq (r := r) (p := p) (ν := ν) c.ref c.angle_eq
  refine ⟨⟨?_, rfl, ?_⟩, fin⟩
  · change sewing a j (r.spacing j) p ν false true e.physical Z ∅
    refine ⟨fit.1, fun _ => rfl, by simp, ?_, by simpa using count, fit.2⟩
    simp only [e, outputSeam, ↓reduceIte, tor, End.down, Run.move, End.sites, image_image,
      image_empty, union_empty, id_eq]
    rfl
  exact fin

end Orient.Swap.Str
