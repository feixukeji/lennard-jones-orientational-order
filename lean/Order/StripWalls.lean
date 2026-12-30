import Order.WallAlternatives
import Order.SelectedIdeal
import Order.WallAllowance

/-! Pointwise estimates on the actual middle tests. Both outputs have
strict wall inequalities. The cost is charged to the fresh ideal input
and to the squared differences on the active strips. -/
noncomputable section
open LJ LJ.Local Set Filter Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

variable {a : Params} {U : Correction} {K : ℝ} {j n : ℕ} {p q : Period}
  {ν : Channel} {x y : Seam} {both : Bool}

def oldStrip (r : Run) (j n : ℕ) (p : Period) (ν : Channel) (x : Seam) :=
  x ∈ r.seams j p ν ∧ ∃ F,
    regularity r.a j F (motion (r.a.R j) (r.spacing j) p ν) ≠ 0 ∧
    ∀ v ∈ region (r.a.R j) (n+1), x.field v = field r.a j (r.spacing j) p ν F v

lemma seam_pair_size (hx : x ∈ (run a U).seams j p ν) (hy : y ∈ (run a U).seams j p ν)
    (v) (hv : v ∈ supplied (a.R j) true false) : ‖x.field v-y.field v‖ ≤ 2*size a j := by
  obtain ⟨lo,hi⟩ := annulus_mem.mp hv
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hx.1.2.2.2.2.2.1 v (in_supplied lo hi))
    (hy.1.2.2.2.2.2.1 v (in_supplied lo hi)))

lemma seam_safe (hb : 0 < a.b) (split : (run a U).Split j p q ν)
    (hx : x ∈ (run a U).seams j p ν) (i : Index a j) : ‖argument a j i x.field‖ < 1 := by
  obtain ⟨_,_,_,_,h⟩ := split
  have g : ∀ z ∈ middle a j p ν (common (a.R j) x.field), z ∈ Ico (0:ℝ) 1 :=
    (h x hx).2.2.2.1
  rw [middle_list hb] at g
  exact (g _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).2

def stripSum (a : Params) (j n : ℕ) (both : Bool) (x y : Patch) :=
  ∑ v ∈ strips (a.R j) (n+1) both,
    stripLoad a j y v * chi (coord (a.R j) (n+1) both v) * ‖x v-y v‖^2

lemma strip_tests {B : ℝ} (pr : speed B) (rs : RefillScale a) (num : Numeric a)
    (v : a.Valid) (cold : a.Cold) (sc : stripScale a B) (sp : (run a U).Split j p q ν)
    (hw : 0 < width (a.R j) (n+1)) (hk : n+1 ≤ last a j)
    (hx : oldStrip (run a U) j n p ν x) (hy : IdealSample (run a U) j p q ν K y)
    (i : Index a j) :
    let arg := argument a j i
    let R := a.R j
    let cost := stripCost B a j n both i x.field y.field
    ‖arg x.field‖ < 1 ∧ ‖arg y.field‖ < 1 ∧ 0 ≤ cost ∧
      Alternative (arg x.field) (arg y.field) (arg (exchange R (n+1) both x.field y.field))
        (1/R) (endTolerance R) cost := by
  have hb := v.2.2.2.2.2.2.2.1
  obtain ⟨xs,X,old,eq⟩ := hx
  obtain ⟨ys,margin,_⟩ := hy
  have w := (close_shoulder (sc.2 j).1 (scale_root8 rs num (le_refl (a.topBit j))) hw
    ((sc.2 j).2.2 _ hk hw)).1
  refine ⟨seam_safe hb sp xs i,seam_safe hb sp ys i,
    wall_alternative hb cold.1 pr rs num sc hw hk i (margin i)
      (seam_pair_size xs ys) ?_⟩
  exact source_margin hb cold.1 hw w old eq i

def WallExchange (r : Run) (D : ℝ) :=
  ∀ j n, n+1 ≤ last r.a j → ∀ p q ν, r.Split j p q ν →
    ∀ (K : ℝ) (both : Bool) (x y : Seam), oldStrip r j n p ν x → IdealSample r j p q ν K y →
    let R := r.a.R j
    let P := exchange R (n+1) both x.field y.field
    let Q := exchange R (n+1) both y.field x.field
    let W := barriers r j p ν
    (∀ i, ‖argument r.a j i P‖ < 1 ∧ ‖argument r.a j i Q‖ < 1) ∧
    W P + W Q - (W x.field + W y.field) ≤
      D/(width R (n+1):ℝ)^2*stripSum r.a j n both x.field y.field + 1

theorem wall_exchange : ∃ D₀ : ℝ, 0 < D₀ ∧ Uniform D fun r _ => WallExchange r D₀ := by
  obtain ⟨C,hC,all⟩ := wall_sum
  obtain ⟨B,hB,profile⟩ := profile_ratio
  have bp := zero_lt_one.trans_le hB
  refine ⟨C*(4096*B),by positivity,fun w => ?_⟩
  filter_upwards [strip_scale w B,refill_scale w,endpoint_price w,strip_uniform w]
    with a sc rs ep mesh'
  intro num v cold U _ j n hk p q ν split K both x y hx hy
  have hw : 0 < width (a.R j) (n+1) := (mesh' num j n hk both).1.trans_le (mesh_le ..)
  have hr := zero_lt_one.trans_le (rs.one num j)
  have cost := ep num j
  have h := all (R := a.R j) (k := n+1) (both := both)
    (by positivity : 0 < 1/(a.R j:ℝ)) (by unfold endTolerance; positivity) cost.1
    v.2.2.2.2.2.2.2.1 U j p ν (middleWeight a j) (middleScale a j)
    (strips (a.R j) (n+1) both) (chi ∘ coord (a.R j) (n+1) both)
    (4096*B/(width (a.R j) (n+1):ℝ)^2) x.field y.field
    (strip_tests (both := both) ⟨hB,profile⟩ rs num v cold (sc num) split hw hk hx hy)
  refine ⟨h.1,h.2.trans (add_le_add (le_of_eq ?_) cost.2)⟩
  rw [← mul_div_assoc]
  rfl

end Orient.Swap.Str
