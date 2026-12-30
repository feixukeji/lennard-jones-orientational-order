import Order.ChartFace
import Order.ChartAverage

noncomputable section
open LJ LJ.Local Real Finset
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

lemma contrast_test (phys : Bool) (u : b.Space) {s : G.Sites} {m : ℕ} (hm : 0 < m)
    (h : G.chartAt s (8*m)) {f : Patch → Plane × Plane} (hf : f ∈ tests m) :
    ‖Mod.four (f (G.diff phys u s))‖^2 ≤ 64*G.gradient phys u/(m:ℝ)^2 := by
  simp only [tests,List.mem_flatMap,List.mem_append,List.mem_map] at hf
  obtain ⟨j,_,rev,_,g⟩ := hf
  rcases g with ⟨v,vect,rfl⟩|g
  · dsimp only
    rw [map_sub]
    refine (Mod.sub_sq _ _).trans ?_
    have e := G.chart_average phys u h hm (by omega) j rev 0 (by simp)
    have mv : - (m:ℤ) ≤ (-(m:ℤ) • v).1 ∧ (-(m:ℤ) • v).1 ≤ 0 ∧
        -(m:ℤ) ≤ (-(m:ℤ) • v).2 ∧ (-(m:ℤ) • v).2 ≤ 0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at vect
      rcases vect with rfl|rfl|rfl|rfl <;> simp
    have a := G.chart_average phys u h (by omega : 0 < 2*m) le_rfl j rev _ mv
    have nn := G.gradient_nn phys u
    have le : 16*G.gradient phys u/((↑(2*m:ℕ)):ℝ)^2 ≤ 16*G.gradient phys u/(m:ℝ)^2 := by
      gcongr; omega
    exact (add_le_add (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (a.trans le) (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)
  split at g
  · rename_i one
    obtain rfl := List.mem_singleton.mp g
    subst m
    rw [Nat.cast_one,one_pow,div_one]
    exact G.chart_face phys u h j rev
  contradiction

lemma contrast_dual {a : Params} (hb : 0 < a.b) (ht : 0 < a.β)
    (phys : Bool) {s : G.Sites} {k : ℕ} (h : G.chartAt s (8*2^k))
    (d : Mod.Test k) (u : b.Space) :
    ‖G.contrast a phys s k d u‖^2 ≤ 64/(a.b^2*a.β*2^k)*G.gradient phys u := by
  have z := G.contrast_test phys u (by positivity) h (List.get_mem _ d)
  rw [contrast,smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,div_pow,
    Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt ht.le]
  change _ * ‖fourCoords ((tests (2^k)).get d (G.diff phys u s))‖^2 ≤ _
  rw [fourCoords_norm,← Mod.four_norm]
  rw [Nat.cast_pow,Nat.cast_ofNat] at z
  refine (mul_le_mul_of_nonneg_left z (by positivity)).trans_eq ?_
  field_simp

end Orient.Vib.Pinned.Net
