import Tetvol.Flatten
import Tetvol.OpenRange
import Tetvol.Contract

/-!
# Plays on closed chains (lower bounds for Theorem T)

A play is a tree of moves on a closed pure 2-chain `X`: F3 (a vertex of degree 3), F4 (a vertex of degree 4, both
flattenings) and FC (an edge `ab` with exactly the triangles `abp`, `baq`: contract `a` onto `b`, or flip `ab` to
`pq`). Each node carries a weight `w` (the vertex count it stands for) and a counter `n`; F3, F4 and the
contraction lower `w` by one, F3 lowers `n` by one, the flip raises `n` by one. `Play.sound`: if every leaf has
`2w − 10 − n ≤ Zvol`, so has the root. The hypotheses at each node are exactly those of `Zvol_deg3`, `Zvol_deg4` and
`Zvol_flip_or_contract`; nothing about nets or degrees is assumed.
-/

namespace Tetvol
open Taut

variable {V : Type*} [LinearOrder V]
set_option linter.unusedSectionVars false

/-- a play tree; `fc a b p q kc kf`: `kc` continues after contracting `a` onto `b`, `kf` after the flip -/
inductive Play (V : Type*) where
  | leaf : Play V
  | f3 (x a b c : V) (k : Play V) : Play V
  | f4 (x y p z q : V) (k1 k2 : Play V) : Play V
  | fc (a b p q : V) (kc kf : Play V) : Play V

/-- `P.ok Leaf X w n`: every move of `P` applies at its node, starting from `X` with weight `w` and counter `n`,
and every leaf satisfies `Leaf` -/
def Play.ok (Leaf : Chain V → ℤ → ℤ → Prop) : Play V → Chain V → ℤ → ℤ → Prop
  | .leaf, X, w, n => Leaf X w n
  | .f3 x a b c k, X, w, n =>
      (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      nbhd x X = ori x a b + ori x b c + ori x c a ∧
      k.ok Leaf (X - nbhd x X + ori a b c) (w - 1) (n - 1)
  | .f4 x y p z q k1 k2, X, w, n =>
      (x ≠ y ∧ x ≠ p ∧ x ≠ z ∧ x ≠ q ∧ y ≠ p ∧ y ≠ z ∧ y ≠ q ∧ p ≠ z ∧ p ≠ q ∧ z ≠ q) ∧
      nbhd x X = ori x y p + ori x p z + ori x z q + ori x q y ∧
      k1.ok Leaf (X - nbhd x X + (ori y p z + ori y z q)) (w - 1) n ∧
      k2.ok Leaf (X - nbhd x X + (ori p z q + ori p q y)) (w - 1) n
  | .fc a b p q kc kf, X, w, n =>
      (a ≠ b ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q ∧ p ≠ q) ∧
      nbhd a (nbhd b X) = ori a b p + ori b a q ∧
      kc.ok Leaf (contract a b X) (w - 1) n ∧
      kf.ok Leaf (X + bdry (tet a b p q)) w (n + 1)

lemma closed_f3 {x a b c : V} {X : Chain V} (hX : bdry X = 0)
    (hS : nbhd x X = ori x a b + ori x b c + ori x c a) : bdry (X - nbhd x X + ori a b c) = 0 := by
  have h : X - nbhd x X + ori a b c = X + bdry (tet x a b c) := by
    rw [hS, bdry_tet, ori_swap23 x c a]; abel
  rw [h, map_add, hX, bdry_bdry, add_zero]

lemma closed_f4a {x y p z q : V} {X : Chain V} (hX : bdry X = 0)
    (hS : nbhd x X = ori x y p + ori x p z + ori x z q + ori x q y) :
    bdry (X - nbhd x X + (ori y p z + ori y z q)) = 0 := by
  have h : X - nbhd x X + (ori y p z + ori y z q) = X + bdry (tet x y p z) + bdry (tet x y z q) := by
    rw [hS, bdry_tet, bdry_tet, ori_swap23 x q y]; abel
  rw [h, map_add, map_add, hX, bdry_bdry, bdry_bdry, add_zero, add_zero]

lemma closed_f4b {x y p z q : V} {X : Chain V} (hX : bdry X = 0)
    (hS : nbhd x X = ori x y p + ori x p z + ori x z q + ori x q y) :
    bdry (X - nbhd x X + (ori p z q + ori p q y)) = 0 := by
  have h : X - nbhd x X + (ori p z q + ori p q y) = X + bdry (tet x p z q) + bdry (tet x p q y) := by
    rw [hS, bdry_tet, bdry_tet, ori_swap23 x p y]; abel
  rw [h, map_add, map_add, hX, bdry_bdry, bdry_bdry, add_zero, add_zero]

/-- **Soundness of plays.** -/
theorem Play.sound {Leaf : Chain V → ℤ → ℤ → Prop}
    (hL : ∀ X w n, Leaf X w n → bdry X = 0 → Pure 3 X → 2 * w - 10 - n ≤ (Zvol X : ℤ)) :
    ∀ (P : Play V) (X : Chain V) (w n : ℤ), bdry X = 0 → Pure 3 X → P.ok Leaf X w n →
      2 * w - 10 - n ≤ (Zvol X : ℤ)
  | .leaf, X, w, n, hX, hP, h => hL X w n h hX hP
  | .f3 x a b c k, X, w, n, hX, hP, ⟨⟨h1, h2, h3, h4, h5, h6⟩, hS, hk⟩ => by
      have ih := Play.sound hL k _ _ _ (closed_f3 hX hS) ((hP.sub (hP.nbhd x)).add (pure_ori h4 h5 h6)) hk
      have he := Zvol_deg3 h1 h2 h3 h4 h5 h6 hX hP hS
      rw [he]; push_cast; omega
  | .f4 x y p z q k1 k2, X, w, n, hX, hP,
      ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hS, hk1, hk2⟩ => by
      have ih1 := Play.sound hL k1 _ _ _ (closed_f4a hX hS)
        ((hP.sub (hP.nbhd x)).add ((pure_ori h5 h6 h8).add (pure_ori h6 h7 h10))) hk1
      have ih2 := Play.sound hL k2 _ _ _ (closed_f4b hX hS)
        ((hP.sub (hP.nbhd x)).add ((pure_ori h8 h9 h10).add (pure_ori h9 (Ne.symm h5) (Ne.symm h7)))) hk2
      have he := Zvol_deg4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hX hP hS
      rw [he]; push_cast; omega
  | .fc a b p q kc kf, X, w, n, hX, hP, ⟨⟨h1, h2, h3, h4, h5, h6⟩, hE, hkc, hkf⟩ => by
      have ihc := Play.sound hL kc _ _ _ (bdry_flat_cone hX a b) (pure_flat_cone hP a b) hkc
      have hfc : bdry (X + bdry (tet a b p q)) = 0 := by rw [map_add, hX, bdry_bdry, add_zero]
      have hfp : Pure 3 (X + bdry (tet a b p q)) := by
        rw [bdry_tet]
        exact hP.add ((((pure_ori h4 h5 h6).sub (pure_ori h2 h3 h6)).add (pure_ori h1 h3 h5)).sub
          (pure_ori h1 h2 h4))
      have ihf := Play.sound hL kf _ _ _ hfc hfp hkf
      have he := Zvol_flip_or_contract h1 h2 h3 h4 h5 h6 hX hE
      have hm : (min (1 + Zvol (X + bdry (tet a b p q))) (2 + Zvol (contract a b X)) : ℤ) ≤ (Zvol X : ℤ) := by
        exact_mod_cast he
      simp only [contract] at ihc hm
      omega

end Tetvol
