/-
  EngstromStability.lean
  Pure-Init Lean 4.36.0 formalization accompanying:
  "Eventual Stabilization of Boij-Soderberg Decomposition Polytopes for
   Powers of Equigenerated Ideals: Resolution of Engstrom's Conjecture"
  Author: Lluis Eriksson
  Zero Mathlib, zero sorry, zero axioms beyond Lean core.
-/

namespace EngstromStability

/-! ## 1. Univariate integer polynomials and eventual sign stabilization -/

abbrev Poly := List Int

def evalPoly : Poly → Int → Int
  | [], _ => 0
  | a :: as, k => a + k * evalPoly as k

def trimPoly : Poly → Poly
  | [] => []
  | a :: as =>
    match trimPoly as with
    | [] => if a == 0 then [] else [a]
    | bs => a :: bs

theorem evalPoly_trimPoly (p : Poly) (k : Int) :
    evalPoly (trimPoly p) k = evalPoly p k := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [trimPoly, evalPoly]
    cases ht : trimPoly as with
    | nil =>
      have h0 : evalPoly as k = 0 := by rw [← ih, ht]; rfl
      by_cases ha : a = 0
      · simp [ha, h0, evalPoly]
      · simp [ha, h0, evalPoly]
    | cons b bs =>
      simp only [evalPoly]
      rw [← ih, ht]
      rfl

def leadCoeff : Poly → Int
  | [] => 0
  | [a] => a
  | _ :: as => leadCoeff as

def sumAbs : Poly → Nat
  | [] => 0
  | a :: as => a.natAbs + sumAbs as

theorem abs_evalPoly_le_pred (p : Poly) (k : Nat) (hk : 1 ≤ k) :
    (evalPoly p (k : Int)).natAbs ≤ sumAbs p * k ^ (p.length - 1) := by
  induction p with
  | nil => simp [evalPoly, sumAbs]
  | cons a as ih =>
    cases as with
    | nil =>
      simp [evalPoly, sumAbs]
    | cons b bs =>
      have hlen : ((a :: b :: bs).length - 1) = (b :: bs).length := by simp
      have hsub : ((b :: bs).length - 1) + 1 = (b :: bs).length := by simp
      simp only [evalPoly, sumAbs]
      have htri : (a + (k : Int) * evalPoly (b :: bs) (k : Int)).natAbs
          ≤ a.natAbs + k * (evalPoly (b :: bs) (k : Int)).natAbs := by
        calc (a + (k : Int) * evalPoly (b :: bs) (k : Int)).natAbs
            ≤ a.natAbs + ((k : Int) * evalPoly (b :: bs) (k : Int)).natAbs :=
              Int.natAbs_add_le _ _
          _ = a.natAbs + k * (evalPoly (b :: bs) (k : Int)).natAbs := by
              rw [Int.natAbs_mul]; simp
      have h1 : a.natAbs ≤ a.natAbs * k ^ (b :: bs).length :=
        Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hk)
      have h2 : k * (evalPoly (b :: bs) (k : Int)).natAbs
          ≤ sumAbs (b :: bs) * k ^ (b :: bs).length := by
        have hstep : k * (evalPoly (b :: bs) (k : Int)).natAbs
            ≤ k * (sumAbs (b :: bs) * k ^ ((b :: bs).length - 1)) :=
          Nat.mul_le_mul_left k ih
        have hpow_eq : k * (sumAbs (b :: bs) * k ^ ((b :: bs).length - 1))
            = sumAbs (b :: bs) * k ^ (b :: bs).length := by
          rw [← hsub, Nat.pow_succ]
          grind
        calc k * (evalPoly (b :: bs) (k : Int)).natAbs
            ≤ k * (sumAbs (b :: bs) * k ^ ((b :: bs).length - 1)) := hstep
          _ = sumAbs (b :: bs) * k ^ (b :: bs).length := hpow_eq
      rw [hlen]
      calc (a + (k : Int) * evalPoly (b :: bs) (k : Int)).natAbs
          ≤ a.natAbs + k * (evalPoly (b :: bs) (k : Int)).natAbs := htri
        _ ≤ a.natAbs * k ^ (b :: bs).length + sumAbs (b :: bs) * k ^ (b :: bs).length :=
            Nat.add_le_add h1 h2
        _ = (a.natAbs + sumAbs (b :: bs)) * k ^ (b :: bs).length := by rw [Nat.add_mul]

private theorem evalPoly_lead_split (p : Poly) (hp : p ≠ []) (k : Int) :
    evalPoly p k =
      evalPoly p.dropLast k + leadCoeff p * (k ^ (p.length - 1)) := by
  induction p with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil =>
      simp [evalPoly, leadCoeff]
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
      have hih : evalPoly (b :: bs) k =
          evalPoly (b :: bs).dropLast k + leadCoeff (b :: bs) * k ^ ((b :: bs).length - 1) :=
        ih hne
      change a + k * evalPoly (b :: bs) k =
        (a + k * evalPoly (b :: bs).dropLast k) +
          leadCoeff (b :: bs) * k ^ (((b :: bs).length - 1) + 1)
      rw [hih, Int.pow_succ]
      grind

theorem poly_eventually_pos (p : Poly) (hpos : 0 < leadCoeff (trimPoly p)) :
    ∃ k0 : Nat, ∀ k : Nat, k > k0 → 0 < evalPoly p (k : Int) := by
  let q := trimPoly p
  have hq_ne : q ≠ [] := by
    intro h
    have : leadCoeff q = 0 := by rw [h]; rfl
    change 0 < leadCoeff q at hpos
    omega
  refine ⟨sumAbs q.dropLast, ?_⟩
  intro k hk
  rw [← evalPoly_trimPoly p (k : Int)]
  change 0 < evalPoly q (k : Int)
  have hk1 : 1 ≤ k := by omega
  rw [evalPoly_lead_split q hq_ne (k : Int)]
  cases hq : q.length with
  | zero =>
    exact absurd (List.eq_nil_of_length_eq_zero hq) hq_ne
  | succ d =>
    cases d with
    | zero =>
      have hdl_nil : q.dropLast = [] :=
        List.eq_nil_of_length_eq_zero (by rw [List.length_dropLast, hq])
      rw [hdl_nil]
      simp [evalPoly]
      exact hpos
    | succ d' =>
      have hlen_dl : q.dropLast.length = d' + 1 := by rw [List.length_dropLast, hq]; simp
      have hbound : (evalPoly q.dropLast (k : Int)).natAbs ≤ sumAbs q.dropLast * k ^ d' := by
        have h := abs_evalPoly_le_pred q.dropLast k hk1
        rw [hlen_dl] at h
        simpa using h
      have hlt_pow : sumAbs q.dropLast * k ^ d' < k ^ (d' + 1) := by
        rw [Nat.pow_succ]
        have hkd_pos : 0 < k ^ d' := Nat.pow_pos (by omega)
        calc sumAbs q.dropLast * k ^ d'
            < k * k ^ d' := Nat.mul_lt_mul_of_pos_right hk hkd_pos
          _ = k ^ d' * k := Nat.mul_comm _ _
      have habs_lt : (evalPoly q.dropLast (k : Int)).natAbs < k ^ (d' + 1) :=
        Nat.lt_of_le_of_lt hbound hlt_pow
      have hlead_ge : (1 : Int) ≤ leadCoeff q := by
        change 0 < leadCoeff q at hpos
        omega
      have hpow_ge : (k : Int) ^ (d' + 1) ≤ leadCoeff q * (k : Int) ^ (d' + 1) := by
        have hp_nn : (0 : Int) ≤ (k : Int) ^ (d' + 1) := Int.pow_nonneg (by omega)
        calc (k : Int) ^ (d' + 1)
            = 1 * (k : Int) ^ (d' + 1) := by rw [Int.one_mul]
          _ ≤ leadCoeff q * (k : Int) ^ (d' + 1) := Int.mul_le_mul_of_nonneg_right hlead_ge hp_nn
      have hpow_cast : ((k ^ (d' + 1) : Nat) : Int) = (k : Int) ^ (d' + 1) :=
        Int.natCast_pow k (d' + 1)
      have hneg_lt : -((k : Int) ^ (d' + 1)) < evalPoly q.dropLast (k : Int) := by
        rw [← hpow_cast]
        omega
      have hsub_eq : d' + 1 + 1 - 1 = d' + 1 := by omega
      rw [hsub_eq]
      omega

theorem poly_eventually_neg (p : Poly) (hneg : leadCoeff (trimPoly p) < 0) :
    ∃ k0 : Nat, ∀ k : Nat, k > k0 → evalPoly p (k : Int) < 0 := by
  let np : Poly := p.map (fun a => -a)
  have heval_np : ∀ q : Poly, ∀ k : Int, evalPoly (q.map (fun a => -a)) k = -evalPoly q k := by
    intro q k
    induction q with
    | nil => simp [evalPoly]
    | cons a as ih =>
      simp only [List.map_cons, evalPoly]
      rw [ih]
      grind
  have htrim_np : ∀ q : Poly, trimPoly (q.map (fun a => -a)) = (trimPoly q).map (fun a => -a) := by
    intro q
    induction q with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, trimPoly]
      rw [ih]
      cases trimPoly as with
      | nil =>
        simp only [List.map_nil]
        by_cases ha : a = 0
        · simp [ha]
        · have hna : (-a == 0) = false := by
            simp only [beq_eq_false_iff_ne]
            omega
          simp [ha, hna]
      | cons b bs =>
        simp [List.map_cons]
  have hlead_np : ∀ q : Poly, leadCoeff (q.map (fun a => -a)) = -leadCoeff q := by
    intro q
    induction q with
    | nil => simp [leadCoeff]
    | cons a as ih =>
      cases as with
      | nil => simp [leadCoeff]
      | cons b bs =>
        simp only [List.map_cons, leadCoeff]
        exact ih
  have hpos_np : 0 < leadCoeff (trimPoly np) := by
    change 0 < leadCoeff (trimPoly (p.map (fun a => -a)))
    rw [htrim_np, hlead_np]
    omega
  obtain ⟨k0, hk0⟩ := poly_eventually_pos np hpos_np
  refine ⟨k0, fun k hk => ?_⟩
  have h := hk0 k hk
  rw [heval_np p k] at h
  omega

def polySign (p : Poly) : Int :=
  let c := leadCoeff (trimPoly p)
  if c > 0 then 1 else if c < 0 then -1 else 0

theorem trimPoly_eq_nil_of_leadCoeff_zero (p : Poly)
    (h : leadCoeff (trimPoly p) = 0) : trimPoly p = [] := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [trimPoly] at h ⊢
    cases ht : trimPoly as with
    | nil =>
      rw [ht] at h
      by_cases ha : a = 0
      · simp [ha]
      · simp [ha, leadCoeff] at h
    | cons b bs =>
      rw [ht] at h
      have h' : leadCoeff (b :: bs) = 0 := by simpa [leadCoeff] using h
      have ih' := ih (by rw [ht]; exact h')
      rw [ht] at ih'
      exact absurd ih' (List.cons_ne_nil b bs)

theorem poly_eventually_const_sign (p : Poly) :
    ∃ k0 : Nat, ∀ k : Nat, k > k0 →
      (polySign p = 1 → 0 < evalPoly p (k : Int)) ∧
      (polySign p = -1 → evalPoly p (k : Int) < 0) ∧
      (polySign p = 0 → evalPoly p (k : Int) = 0) := by
  unfold polySign
  by_cases hp : leadCoeff (trimPoly p) > 0
  · obtain ⟨k0, hk0⟩ := poly_eventually_pos p hp
    exact ⟨k0, fun k hk => ⟨fun _ => hk0 k hk, by simp [hp], by simp [hp]⟩⟩
  · by_cases hn : leadCoeff (trimPoly p) < 0
    · obtain ⟨k0, hk0⟩ := poly_eventually_neg p hn
      exact ⟨k0, fun k hk => ⟨by simp [hp, hn], fun _ => hk0 k hk, by simp [hp, hn]⟩⟩
    · have hz : leadCoeff (trimPoly p) = 0 := by omega
      have ht : trimPoly p = [] := trimPoly_eq_nil_of_leadCoeff_zero p hz
      refine ⟨0, fun k _ => ⟨by simp [hz], by simp [hz], fun _ => ?_⟩⟩
      rw [← evalPoly_trimPoly, ht]
      rfl

/-! ## 2. Univariate rational functions and simultaneous threshold -/

structure RatFun where
  num : Poly
  den : Poly
deriving Repr

def scalePoly (a : Int) (p : Poly) : Poly := p.map (fun b => a * b)

def addPoly : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: addPoly as bs

def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | a :: as, q => addPoly (scalePoly a q) (0 :: mulPoly as q)

theorem evalPoly_scalePoly (a : Int) (p : Poly) (k : Int) :
    evalPoly (scalePoly a p) k = a * evalPoly p k := by
  induction p with
  | nil => simp [scalePoly, evalPoly]
  | cons b bs ih =>
    simp only [scalePoly, List.map_cons, evalPoly]
    change a * b + k * evalPoly (scalePoly a bs) k = a * (b + k * evalPoly bs k)
    rw [ih]
    grind

theorem evalPoly_addPoly (p q : Poly) (k : Int) :
    evalPoly (addPoly p q) k = evalPoly p k + evalPoly q k := by
  induction p generalizing q with
  | nil => simp [addPoly, evalPoly]
  | cons a as ih =>
    cases q with
    | nil => simp [addPoly, evalPoly]
    | cons b bs =>
      simp only [addPoly, evalPoly]
      rw [ih bs]
      grind

theorem evalPoly_mulPoly (p q : Poly) (k : Int) :
    evalPoly (mulPoly p q) k = evalPoly p k * evalPoly q k := by
  induction p with
  | nil => simp [mulPoly, evalPoly]
  | cons a as ih =>
    simp only [mulPoly, evalPoly]
    rw [evalPoly_addPoly, evalPoly_scalePoly]
    simp only [evalPoly, Int.zero_add]
    rw [ih]
    grind

theorem rat_eventually_const_sign (f : RatFun) (hden : trimPoly f.den ≠ []) :
    ∃ k0 : Nat, ∀ k : Nat, k > k0 →
      evalPoly f.den (k : Int) ≠ 0 ∧
      (polySign (mulPoly f.num f.den) = 1 → 0 < evalPoly f.num (k : Int) * evalPoly f.den (k : Int)) ∧
      (polySign (mulPoly f.num f.den) = -1 → evalPoly f.num (k : Int) * evalPoly f.den (k : Int) < 0) ∧
      (polySign (mulPoly f.num f.den) = 0 → evalPoly f.num (k : Int) = 0) := by
  have hd_lead_ne : leadCoeff (trimPoly f.den) ≠ 0 := by
    intro h0
    exact hden (trimPoly_eq_nil_of_leadCoeff_zero f.den h0)
  have hden_ev : ∃ k1 : Nat, ∀ k : Nat, k > k1 → evalPoly f.den (k : Int) ≠ 0 := by
    by_cases hp : leadCoeff (trimPoly f.den) > 0
    · obtain ⟨k1, hk1⟩ := poly_eventually_pos f.den hp
      exact ⟨k1, fun k hk => by have := hk1 k hk; omega⟩
    · have hn : leadCoeff (trimPoly f.den) < 0 := by omega
      obtain ⟨k1, hk1⟩ := poly_eventually_neg f.den hn
      exact ⟨k1, fun k hk => by have := hk1 k hk; omega⟩
  obtain ⟨k1, hk1⟩ := hden_ev
  obtain ⟨k2, hk2⟩ := poly_eventually_const_sign (mulPoly f.num f.den)
  refine ⟨max k1 k2, fun k hk => ?_⟩
  have hd := hk1 k (by omega)
  have hs := hk2 k (by omega)
  rw [evalPoly_mulPoly] at hs
  refine ⟨hd, hs.1, hs.2.1, fun hz => ?_⟩
  rcases Int.mul_eq_zero.mp (hs.2.2 hz) with hn0 | hd0
  · exact hn0
  · exact absurd hd0 hd

theorem rat_family_threshold (fs : List RatFun)
    (hden : ∀ f ∈ fs, trimPoly f.den ≠ []) :
    ∃ k0 : Nat, ∀ f ∈ fs, ∀ k : Nat, k > k0 →
      evalPoly f.den (k : Int) ≠ 0 ∧
      (polySign (mulPoly f.num f.den) = 1 → 0 < evalPoly f.num (k : Int) * evalPoly f.den (k : Int)) ∧
      (polySign (mulPoly f.num f.den) = -1 → evalPoly f.num (k : Int) * evalPoly f.den (k : Int) < 0) ∧
      (polySign (mulPoly f.num f.den) = 0 → evalPoly f.num (k : Int) = 0) := by
  induction fs with
  | nil =>
    exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | cons f rest ih =>
    obtain ⟨k1, hk1⟩ := rat_eventually_const_sign f (hden f (by simp))
    obtain ⟨k2, hk2⟩ := ih (fun g hg => hden g (by simp [hg]))
    refine ⟨max k1 k2, fun g hg k hk => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hmem
    · exact hk1 k (by omega)
    · exact hk2 g hmem k (by omega)

/-! ## 3. Zero-set poset (face lattice) stabilization -/

def allZeroSym (v : List RatFun) (J : List Nat) : Prop :=
  ∀ j ∈ J, ∀ f, v[j]? = some f → trimPoly f.num = []

def allZeroEval (k : Nat) (v : List RatFun) (J : List Nat) : Prop :=
  ∀ j ∈ J, ∀ f, v[j]? = some f → evalPoly f.num (k : Int) = 0

def flattenVerts (verts : List (List RatFun)) : List RatFun :=
  verts.foldr (· ++ ·) []

theorem mem_flattenVerts {verts : List (List RatFun)} {v : List RatFun} {f : RatFun}
    (hv : v ∈ verts) (hf : f ∈ v) : f ∈ flattenVerts verts := by
  induction verts with
  | nil => exact absurd hv List.not_mem_nil
  | cons w ws ih =>
    simp only [flattenVerts, List.foldr_cons, List.mem_append]
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact Or.inl hf
    · exact Or.inr (ih hmem)

theorem zero_set_stabilizes (verts : List (List RatFun))
    (hden : ∀ f ∈ flattenVerts verts, trimPoly f.den ≠ []) :
    ∃ k0 : Nat, ∀ k : Nat, k > k0 →
      ∀ v ∈ verts, ∀ J : List Nat,
        allZeroEval k v J ↔ allZeroSym v J := by
  obtain ⟨k0, hk0⟩ := rat_family_threshold (flattenVerts verts) hden
  refine ⟨k0, fun k hk v hv J => ?_⟩
  constructor
  · intro hev j hj f hget
    have hf_flat : f ∈ flattenVerts verts := mem_flattenVerts hv (List.mem_of_getElem? hget)
    have ⟨_, hpos, hneg, _⟩ := hk0 f hf_flat k hk
    have hfn0 : evalPoly f.num (k : Int) = 0 := hev j hj f hget
    have hmul0 : evalPoly f.num (k : Int) * evalPoly f.den (k : Int) = 0 := by
      rw [hfn0, Int.zero_mul]
    have hsign0 : polySign (mulPoly f.num f.den) = 0 := by
      unfold polySign at hpos hneg ⊢
      by_cases hp : leadCoeff (trimPoly (mulPoly f.num f.den)) > 0
      · have := hpos (by simp [hp]); omega
      · by_cases hn : leadCoeff (trimPoly (mulPoly f.num f.den)) < 0
        · have := hneg (by simp [hp, hn]); omega
        · simp [hp, hn]
    by_cases hnum_nil : trimPoly f.num = []
    · exact hnum_nil
    · have hmz : trimPoly (mulPoly f.num f.den) = [] := by
        unfold polySign at hsign0
        by_cases hp : leadCoeff (trimPoly (mulPoly f.num f.den)) > 0
        · simp [hp] at hsign0
        · by_cases hn : leadCoeff (trimPoly (mulPoly f.num f.den)) < 0
          · simp [hp, hn] at hsign0
          · exact trimPoly_eq_nil_of_leadCoeff_zero _ (by omega)
      have hzero_all : ∀ t : Nat, evalPoly f.num (t : Int) * evalPoly f.den (t : Int) = 0 := by
        intro t
        rw [← evalPoly_mulPoly, ← evalPoly_trimPoly, hmz]; rfl
      have hne_ev : ∀ p : Poly, trimPoly p ≠ [] →
          ∃ kt : Nat, ∀ t : Nat, t > kt → evalPoly p (t : Int) ≠ 0 := by
        intro p hp
        have hlp : leadCoeff (trimPoly p) ≠ 0 :=
          fun h0 => hp (trimPoly_eq_nil_of_leadCoeff_zero p h0)
        by_cases hpp : leadCoeff (trimPoly p) > 0
        · obtain ⟨kt, hkt⟩ := poly_eventually_pos p hpp
          exact ⟨kt, fun t ht => by have := hkt t ht; omega⟩
        · obtain ⟨kt, hkt⟩ := poly_eventually_neg p (by omega)
          exact ⟨kt, fun t ht => by have := hkt t ht; omega⟩
      obtain ⟨ka, hka⟩ := hne_ev f.num hnum_nil
      obtain ⟨kb, hkb⟩ := hne_ev f.den (hden f hf_flat)
      let t := max ka kb + 1
      rcases Int.mul_eq_zero.mp (hzero_all t) with h1 | h2
      · exact absurd h1 (hka t (by omega))
      · exact absurd h2 (hkb t (by omega))
  · intro hsym j hj f hget
    rw [← evalPoly_trimPoly, hsym j hj f hget]
    rfl

/-! ## 4. Standard-form polytope face-lattice characterization -/

def dotInt : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dotInt as bs
  | _, _ => 0

theorem dotInt_add_right (c u v : List Int) (huv : u.length = v.length) :
    dotInt c (List.zipWith (· + ·) u v) = dotInt c u + dotInt c v := by
  induction c generalizing u v with
  | nil => simp [dotInt]
  | cons ci cs ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [dotInt]
      | cons _ _ => simp at huv
    | cons ui us =>
      cases v with
      | nil => simp at huv
      | cons vi vs =>
        simp only [List.zipWith_cons_cons, dotInt]
        have hlen : us.length = vs.length := by simpa using huv
        rw [ih us vs hlen, Int.mul_add]
        omega

theorem dotInt_scale_right (M : Int) (c u : List Int) :
    dotInt c (u.map (fun x => M * x)) = M * dotInt c u := by
  induction c generalizing u with
  | nil => simp [dotInt]
  | cons ci cs ih =>
    cases u with
    | nil => simp [dotInt]
    | cons ui us =>
      simp only [List.map_cons, dotInt]
      rw [ih us]
      grind

theorem face_coord_perturbation (M : Int) (_hM : 0 < M) (c wStar w : List Int)
    (_hlen : wStar.length = w.length)
    (hmin_w : dotInt c wStar ≤ dotInt c w)
    (hmin_pert : (M + 1) * dotInt c wStar - dotInt c w ≥ dotInt c wStar * M) :
    dotInt c w = dotInt c wStar := by
  have h1 : (M + 1) * dotInt c wStar = dotInt c wStar * M + dotInt c wStar := by grind
  omega

theorem face_coord_characterization (cStar cW : Int)
    (hle : cStar ≤ cW)
    (hpert : cStar ≤ cStar + (cStar - cW)) :
    cW = cStar := by
  omega

/-! ## 5. Codimension lower bound via Lagrange divided-difference vanishing -/

theorem codim_forces_zero_weights : ∀ (ws cs : List Int),
    ws.length = cs.length →
    (∀ w ∈ ws, 0 ≤ w) →
    (∀ c ∈ cs, 0 < c) →
    dotInt ws cs = 0 →
    ∀ w ∈ ws, w = 0
  | [], [], _, _, _, _, _, hw => absurd hw List.not_mem_nil
  | w :: ws, c :: cs, hlen, hwn, hcp, hsum, x, hx => by
    simp only [dotInt] at hsum
    have hw_nn : 0 ≤ w := hwn w (by simp)
    have hc_pos : 0 < c := hcp c (by simp)
    have hrest_nn : 0 ≤ dotInt ws cs := by
      have hlen' : ws.length = cs.length := by simpa using hlen
      have hwn' : ∀ z ∈ ws, 0 ≤ z := fun z hz => hwn z (by simp [hz])
      have hcp' : ∀ z ∈ cs, 0 < z := fun z hz => hcp z (by simp [hz])
      clear hx hsum hw_nn hc_pos w c hlen hwn hcp
      induction ws generalizing cs with
      | nil => simp [dotInt]
      | cons a as ih =>
        cases cs with
        | nil => simp [dotInt]
        | cons b bs =>
          simp only [dotInt]
          have ha : 0 ≤ a := hwn' a (by simp)
          have hb : 0 < b := hcp' b (by simp)
          have hab : 0 ≤ a * b := Int.mul_nonneg ha (by omega)
          have htail : 0 ≤ dotInt as bs :=
            ih bs (by simpa using hlen')
              (fun z hz => hwn' z (by simp [hz]))
              (fun z hz => hcp' z (by simp [hz]))
          omega
    have hwc_nn : 0 ≤ w * c := Int.mul_nonneg hw_nn (by omega)
    have hwc0 : w * c = 0 := by omega
    have hrest0 : dotInt ws cs = 0 := by omega
    have hw0 : w = 0 := by
      rcases Int.mul_eq_zero.mp hwc0 with h1 | h2
      · exact h1
      · omega
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hw0
    · exact codim_forces_zero_weights ws cs (by simpa using hlen)
        (fun z hz => hwn z (by simp [hz]))
        (fun z hz => hcp z (by simp [hz]))
        hrest0 x hmem

/-! ## 6. Exact all-`k` symbolic verification of Engstrom's `P_6` example (and 3 errata) -/

def binom4_24 (x : Int) : Int := x * (x - 1) * (x - 2) * (x - 3)

def p6_e0 (k : Int) : Int :=
  24 * 1
  - binom4_24 (k + 4)
  + (4 * binom4_24 (k + 3) + 24 * k * (k + 2))
  - (6 * binom4_24 (k + 2) + 24 * 2 * k * (k + 1))
  + (4 * binom4_24 (k + 1) + 24 * k * k)
  - binom4_24 k

def p6_e1 (k : Int) : Int :=
  - (2 * k) * binom4_24 (k + 4)
  + ((2 * k + 1) * 4 * binom4_24 (k + 3) + (2 * k + 2) * 24 * k * (k + 2))
  - ((2 * k + 2) * 6 * binom4_24 (k + 2) + (2 * k + 3) * 24 * 2 * k * (k + 1))
  + ((2 * k + 3) * 4 * binom4_24 (k + 1) + (2 * k + 4) * 24 * k * k)
  - (2 * k + 4) * binom4_24 k

def p6_e2 (k : Int) : Int :=
  - (2 * k) ^ 2 * binom4_24 (k + 4)
  + ((2 * k + 1) ^ 2 * 4 * binom4_24 (k + 3) + (2 * k + 2) ^ 2 * 24 * k * (k + 2))
  - ((2 * k + 2) ^ 2 * 6 * binom4_24 (k + 2) + (2 * k + 3) ^ 2 * 24 * 2 * k * (k + 1))
  + ((2 * k + 3) ^ 2 * 4 * binom4_24 (k + 1) + (2 * k + 4) ^ 2 * 24 * k * k)
  - (2 * k + 4) ^ 2 * binom4_24 k

theorem p6_moments_vanish (k : Int) :
    p6_e0 k = 0 ∧ p6_e1 k = 0 ∧ p6_e2 k = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [p6_e0, binom4_24]; grind
  · simp only [p6_e1, binom4_24]; grind
  · simp only [p6_e2, binom4_24]; grind

def p6_D (k : Int) : Int := 4 * (k + 1) * (k + 2) * (2 * k + 1) * (2 * k + 3)

def p6_v1 (k : Int) : List Int := [
  0,
  0,
  4 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 1),
  (k + 2) * (k - 2) * (k - 1) * (7 * k + 15),
  4 * (2 * k + 3) * (k - 1) * (2 * k + 5),
  4 * (k + 1) * (k + 1) * (4 * k + 5),
  0,
  (k + 2) * (k - 3) * (k - 2) * (k - 1)
]

def p6_v2 (k : Int) : List Int := [
  4 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 3),
  0,
  0,
  (k + 2) * (k - 2) * (k - 1) * (7 * k + 15),
  4 * (2 * k + 3) * (k * k - 7),
  4 * (k + 1) * (k + 1) * (2 * k + 1),
  4 * (k + 1) * (k + 2) * (2 * k + 1),
  (k + 2) * (k - 3) * (k - 2) * (k - 1)
]

def p6_v3 (k : Int) : List Int := [
  0,
  8 * (k + 1) * (k + 1) * (k + 2) * (k + 2),
  0,
  (k + 2) * (k - 2) * (k - 1) * (7 * k + 15),
  4 * (2 * k + 3) * (k - 1) * (2 * k + 5),
  4 * (k + 1) * (k - 1) * (k + 1),
  4 * (k + 1) * (k + 2) * (2 * k + 1),
  (k + 2) * (k - 3) * (k - 2) * (k - 1)
]

theorem p6_vertices_sum_one (k : Int) :
    (p6_v1 k).foldl (· + ·) 0 = p6_D k ∧
    (p6_v2 k).foldl (· + ·) 0 = p6_D k ∧
    (p6_v3 k).foldl (· + ·) 0 = p6_D k := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [p6_v1, p6_D, List.foldl_cons, List.foldl_nil]; grind
  · simp only [p6_v2, p6_D, List.foldl_cons, List.foldl_nil]; grind
  · simp only [p6_v3, p6_D, List.foldl_cons, List.foldl_nil]; grind

/-- Exact division-free cleared-denominator Boij-Soderberg equations for `S / I(P_6)^k`. -/
def p6_all9_exact (k : Int) (w0 w1 w2 w3 w4 w5 w6 w7 : Int) : Prop :=
  let D := p6_D k
  -- Row 0: (0,0)
  (w0 + w1 + w2 + w3 + w4 + w5 + w6 + w7 = D) ∧
  -- Row 1: (1,2k), scaled by 24
  (24 * (k + 1) * (2 * k + 1) * w0
   + 8 * (2 * k + 1) * (2 * k + 3) * w1
   + 8 * (k + 1) * (2 * k + 3) * w2
   + 8 * (k + 1) * (2 * k + 1) * (2 * k + 3) * w3
   + 12 * (k + 1) * (k + 2) * (2 * k + 1) * w4
   + 4 * (k + 2) * (2 * k + 1) * (2 * k + 3) * w5
   + 4 * (k + 1) * (k + 2) * (2 * k + 3) * w6
   + 4 * (k + 1) * (k + 2) * (2 * k + 1) * (2 * k + 3) * w7
   = (k + 1) * (k + 2) * (k + 3) * (k + 4) * D) ∧
  -- Row 2: (2,2k+1), scaled by 6*(2k+1)
  (24 * k * (k + 1) * w0
   + 6 * k * (2 * k + 3) * w1
   + 12 * k * (k + 1) * (2 * k + 3) * w3
   + 16 * k * (k + 1) * (k + 2) * w4
   + 4 * k * (k + 2) * (2 * k + 3) * w5
   + 8 * k * (k + 1) * (k + 2) * (2 * k + 3) * w7
   = k * (k + 1) * (k + 2) * (k + 3) * D) ∧
  -- Row 3: (2,2k+2), scaled by 2*(k+1)
  (k * (2 * k + 3) * w2
   + k * (k + 2) * (2 * k + 3) * w6
   = k * (k + 2) * D) ∧
  -- Row 4: (3,2k+2), scaled by 4*(k+1)
  (4 * k * (2 * k + 1) * w0
   + 4 * k * (2 * k + 1) * (2 * k + 3) * w3
   + 4 * k * (k + 2) * (2 * k + 1) * w4
   + 4 * k * (k + 2) * (2 * k + 1) * (2 * k + 3) * w7
   = k * (k - 1) * (k + 1) * (k + 2) * D) ∧
  -- Row 5: (3,2k+3), scaled by 3*(2k+3)
  (k * (2 * k + 1) * w1
   + 4 * k * (k + 1) * w2
   + 2 * k * (k + 2) * (2 * k + 1) * w5
   + 8 * k * (k + 1) * (k + 2) * w6
   = 6 * k * (k + 1) * D) ∧
  -- Row 6: (4,2k+3), scaled by 6*(2k+3)
  (4 * k * (k + 1) * (2 * k + 1) * w3
   + 8 * k * (k + 1) * (k + 2) * (2 * k + 1) * w7
   = k * (k - 2) * (k - 1) * (k + 1) * D) ∧
  -- Row 7: (4,2k+4), scaled by 6*(k+2)
  (k * (k + 1) * (2 * k + 1) * w4
   + k * (2 * k + 1) * (2 * k + 3) * w5
   + 3 * k * (k + 1) * (2 * k + 3) * w6
   = 6 * k * k * D) ∧
  -- Row 8: (5,2k+4), scaled by 24*(k+2)
  (4 * k * (k + 1) * (2 * k + 1) * (2 * k + 3) * w7
   = k * (k - 3) * (k - 2) * (k - 1) * D)

theorem p6_v1_satisfies_all9 (k : Int) :
    p6_all9_exact k
      0 0
      (4 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 1))
      ((k + 2) * (k - 2) * (k - 1) * (7 * k + 15))
      (4 * (2 * k + 3) * (k - 1) * (2 * k + 5))
      (4 * (k + 1) * (k + 1) * (4 * k + 5))
      0
      ((k + 2) * (k - 3) * (k - 2) * (k - 1)) := by
  unfold p6_all9_exact p6_D
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem p6_v2_satisfies_all9 (k : Int) :
    p6_all9_exact k
      (4 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 3))
      0 0
      ((k + 2) * (k - 2) * (k - 1) * (7 * k + 15))
      (4 * (2 * k + 3) * (k * k - 7))
      (4 * (k + 1) * (k + 1) * (2 * k + 1))
      (4 * (k + 1) * (k + 2) * (2 * k + 1))
      ((k + 2) * (k - 3) * (k - 2) * (k - 1)) := by
  unfold p6_all9_exact p6_D
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem p6_v3_satisfies_all9 (k : Int) :
    p6_all9_exact k
      0
      (8 * (k + 1) * (k + 1) * (k + 2) * (k + 2))
      0
      ((k + 2) * (k - 2) * (k - 1) * (7 * k + 15))
      (4 * (2 * k + 3) * (k - 1) * (2 * k + 5))
      (4 * (k + 1) * (k - 1) * (k + 1))
      (4 * (k + 1) * (k + 2) * (2 * k + 1))
      ((k + 2) * (k - 3) * (k - 2) * (k - 1)) := by
  unfold p6_all9_exact p6_D
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem p6_all_coords_pos (k : Int) (hk : 4 ≤ k) :
    0 < p6_D k ∧
    0 < 4 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 1) ∧
    0 < 4 * (k + 1) * (k + 2) * (k + 2) * (2 * k + 3) ∧
    0 < 8 * (k + 1) * (k + 1) * (k + 2) * (k + 2) ∧
    0 < (k + 2) * (k - 2) * (k - 1) * (7 * k + 15) ∧
    0 < 4 * (2 * k + 3) * (k - 1) * (2 * k + 5) ∧
    0 < 4 * (2 * k + 3) * (k * k - 7) ∧
    0 < 4 * (k + 1) * (k + 1) * (4 * k + 5) ∧
    0 < 4 * (k + 1) * (k + 1) * (2 * k + 1) ∧
    0 < 4 * (k + 1) * (k - 1) * (k + 1) ∧
    0 < 4 * (k + 1) * (k + 2) * (2 * k + 1) ∧
    0 < (k + 2) * (k - 3) * (k - 2) * (k - 1) := by
  unfold p6_D
  have h1 : 0 < k + 1 := by omega
  have h2 : 0 < k + 2 := by omega
  have h3 : 0 < 2 * k + 1 := by omega
  have h4 : 0 < 2 * k + 3 := by omega
  have h5 : 0 < 2 * k + 5 := by omega
  have h6 : 0 < 4 * k + 5 := by omega
  have h7 : 0 < 7 * k + 15 := by omega
  have h8 : 0 < k - 1 := by omega
  have h9 : 0 < k - 2 := by omega
  have h10 : 0 < k - 3 := by omega
  have h11 : 0 < k * k - 7 := by
    have : 16 ≤ k * k := Int.mul_le_mul hk hk (by omega) (by omega)
    omega
  have mulp : ∀ {a b : Int}, 0 < a → 0 < b → 0 < a * b := fun ha hb => Int.mul_pos ha hb
  exact ⟨mulp (mulp (mulp (mulp (by omega) h1) h2) h3) h4,
         mulp (mulp (mulp (mulp (by omega) h1) h2) h2) h3,
         mulp (mulp (mulp (mulp (by omega) h1) h2) h2) h4,
         mulp (mulp (mulp (mulp (by omega) h1) h1) h2) h2,
         mulp (mulp (mulp h2 h9) h8) h7,
         mulp (mulp (mulp (by omega) h4) h8) h5,
         mulp (mulp (by omega) h4) h11,
         mulp (mulp (mulp (by omega) h1) h1) h6,
         mulp (mulp (mulp (by omega) h1) h1) h3,
         mulp (mulp (mulp (by omega) h1) h8) h1,
         mulp (mulp (mulp (by omega) h1) h2) h3,
         mulp (mulp (mulp h2 h10) h9) h8⟩

theorem p6_vertices_distinct (k : Int) (hk : 4 ≤ k) :
    p6_v1 k ≠ p6_v2 k ∧ p6_v1 k ≠ p6_v3 k ∧ p6_v2 k ≠ p6_v3 k := by
  have hp := p6_all_coords_pos k hk
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun l => l[0]?) h
    simp [p6_v1, p6_v2] at h0
    omega
  · intro h
    have h1 := congrArg (fun l => l[1]?) h
    simp [p6_v1, p6_v3] at h1
    omega
  · intro h
    have h0 := congrArg (fun l => l[0]?) h
    simp [p6_v2, p6_v3] at h0
    omega

theorem p6_engstrom_errata_k4 :
    ((7 * 4 + 5) * (4 - 1) * (4 - 2) * 330 ≠ 43 * (4 * (2 * 4 + 3) * (2 * 4 + 1) * (4 + 1))) ∧
    ((2 * (4 + 2) * (4 + 2)) * 33 ≠ 20 * ((2 * 4 + 3) * (2 * 4 + 1))) ∧
    ((4 + 1) * 66 ≠ 5 * ((2 * 4 + 3) * (2 * 4 + 1) * (4 + 2))) := by
  decide

/-! ## 7. Exact all-`k` symbolic verification of `P_5` (`k ≥ 3`) -/

def p5_D (k : Int) : Int := 4 * (k + 1) * (2 * k + 1) * (2 * k + 3)

/-- Exact division-free cleared-denominator Boij-Soderberg equations for `S / I(P_5)^k`. -/
def p5_all7_exact (k : Int) (w0 w1 w2 w3 w4 w5 : Int) : Prop :=
  let D := p5_D k
  -- Row 0: (0,0)
  (w0 + w1 + w2 + w3 + w4 + w5 = D) ∧
  -- Row 1: (1,2k), scaled by 6
  (6 * (2 * k + 1) * w0
   + 6 * (k + 1) * w1
   + 6 * (k + 1) * (2 * k + 1) * w2
   + 2 * (2 * k + 1) * (2 * k + 3) * w3
   + 2 * (k + 1) * (2 * k + 3) * w4
   + 2 * (k + 1) * (2 * k + 1) * (2 * k + 3) * w5
   = (k + 1) * (k + 2) * (k + 3) * D) ∧
  -- Row 2: (2,2k+1), scaled by 2
  (4 * k * w0
   + 8 * k * (k + 1) * w2
   + 2 * k * (2 * k + 3) * w3
   + 4 * k * (k + 1) * (2 * k + 3) * w5
   = k * (k + 1) * (k + 2) * D) ∧
  -- Row 3: (2,2k+2), scaled by 1
  (k * w1
   + k * (2 * k + 3) * w4
   = k * D) ∧
  -- Row 4: (3,2k+2), scaled by 2
  (2 * k * (2 * k + 1) * w2
   + 2 * k * (2 * k + 1) * (2 * k + 3) * w5
   = k * (k - 1) * (k + 1) * D) ∧
  -- Row 5: (3,2k+3), scaled by 3
  (k * (2 * k + 1) * w3
   + 4 * k * (k + 1) * w4
   = 3 * k * D) ∧
  -- Row 6: (4,2k+3), scaled by 6
  (4 * k * (k + 1) * (2 * k + 1) * w5
   = k * (k - 2) * (k - 1) * D)

theorem p5_u1_satisfies_all7 (k : Int) :
    p5_all7_exact k
      (2 * (k + 1) * (k + 1) * (2 * k + 3))
      0
      ((2 * k + 3) * (k - 1) * (5 * k + 8))
      (4 * (k + 1) * (2 * k + 5))
      (4 * (k + 1) * (2 * k + 1))
      ((2 * k + 3) * (k - 2) * (k - 1)) := by
  unfold p5_all7_exact p5_D
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

theorem p5_u2_satisfies_all7 (k : Int) :
    p5_all7_exact k
      0
      ((k + 1) * (2 * k + 1) * (2 * k + 3))
      ((2 * k + 3) * (k - 1) * (5 * k + 8))
      (12 * (k + 1) * (k + 2))
      (3 * (k + 1) * (2 * k + 1))
      ((2 * k + 3) * (k - 2) * (k - 1)) := by
  unfold p5_all7_exact p5_D
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

end EngstromStability
