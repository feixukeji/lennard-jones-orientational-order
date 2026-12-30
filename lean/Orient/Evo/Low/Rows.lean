import Orient.Evo.Low.Chosen
import Orient.Evo.Low.Weight

noncomputable section
open LJ LJ.Local Set
open scoped Classical Fin.CommRing
namespace Orient.Evo.Low
open Concrete

def row (s : ℕ) (Y : Patch) (f : ℝ → ℝ) :=
  ([(0,0),(1,0),(0,1),(1,1)] : List Lattice).map (fun d =>
    f (frob (grad Y s 0 - grad Y (2*s) (-(s:ℤ) • d)))) ++
  if s = 1 then [f (frob (Framed.bend Y))] else []

def oriented (s : ℕ) (Y : Patch) (f : ℝ → ℝ) (i : Fin 6) :=
  [false,true].flatMap fun b => row s (Y ∘ turn i b) f

lemma by_direction (k : ℕ) (Y : Patch) (f : ℝ → ℝ) :
    (lengths Y 0 k).map f = (List.finRange 6).flatMap (oriented (2^k) Y f) := by
  unfold oriented
  simp only [lengths,tests,List.map_flatMap,List.map_append,List.map_map,
    Function.comp_def,zero_add,row]
  split <;> rfl

lemma row_eq {s : ℕ} {L : Map} {a b : Plane} {Y Z : Patch} {f g : ℝ → ℝ}
    (h : Framed s L a b Y Z) (p : 0 < s)
    (e : ∀ z, f (frob (both L z)) = g (frob z)) : row s Y f = row s Z g := by
  unfold row
  congr 1
  · apply List.map_congr_left
    intro d hd
    rw [h.test hd p,e]
  split
  · rw [h.bend_eq p,e]
  rfl

lemma shift_perm (i : Fin 6) :
    ((List.finRange 6).map (i + ·)).Perm (List.finRange 6) := by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange 6).map
    (add_right_injective i)) (List.nodup_finRange 6)).mpr
  intro j
  rw [List.mem_map]
  exact ⟨fun _ => by simp,fun _ => ⟨j-i,by simp,by simp⟩⟩

variable {r : Run} {p : Period} {j : ℕ} [NeZero (r.a.M j)]

lemma rows_perm {Y : Patch} {u : Field (r.a.M j)} {x : Plane} {z : Lattice}
    {i : Fin 6} {k : ℕ}
    (eq : ∀ v, hex v ≤ 4*2^k+1 → Y v = net r j p u x (z+spin i v)) :
    ((lengths Y 0 k).map (fun w => Real.sqrt (2^k)*w/r.a.b)).Perm
      (Rows r j u (red (r.a.M j) z) k) := by
  let f := fun w => Real.sqrt (2^k)*w/r.a.b
  let g := fun w => Real.sqrt (2^k)*w/(r.a.b*Real.sqrt r.a.β)
  let Z := periodic u (red (r.a.M j) z)
  have e (v) : f (frob (both (scaledRot p r.a.β) v)) = g (frob v) := by
    rw [norm_both (by positivity) (scaledRot_norm p r.a.β)]
    unfold f g
    rw [div_mul_eq_div_div]
    ring
  have d (m : Fin 6) : oriented (2^k) Y f m = oriented (2^k) Z g (i+m) := by
    unfold oriented
    apply congrArg (fun g : Bool → List ℝ => [false,true].flatMap g)
    funext b
    obtain ⟨a,d,h⟩ := framing eq m b
    exact row_eq h (by positivity) e
  rw [Rows,scaled,by_direction,by_direction]
  have q := (shift_perm i).flatMap_right (oriented (2^k) Z g)
  rw [List.flatMap_map] at q
  rw [show oriented (2^k) Y f = oriented (2^k) Z g ∘ (i + ·) from funext d]
  exact q

lemma wrap_index (ref : r.reference j p) (u : Field (r.a.M j)) (x : Plane) (i : Index r j) :
    ∃ z : Lattice, red (r.a.M j) z = i ∧
      p.wrap (placeField r j p u x i) = net r j p u x z := by
  obtain ⟨v,hv⟩ := (p.wrap_spec (placeField r j p u x i)).2
  refine ⟨repIdx i + r.a.M j • (-v),by rw [red_add,red_rep,red_mul,add_zero],?_⟩
  rw [net_shift ref,net_rep,show p.shift (-v) = -p.shift v by
    rw [← zero_sub v,p.shift_sub,p.shift_zero,zero_sub]]
  exact (eq_sub_iff_add_eq.mpr hv.symm).trans (sub_eq_add_neg _ _)

end Orient.Evo.Low
