import Mathlib

namespace PC000257

/-- The open square lattice with `q` qudit slots per cell. -/
abbrev Site (L q : ℕ) := Fin (6 * L) × Fin (6 * L) × Fin q

abbrev Region (L q : ℕ) := Finset (Site L q)

abbrev Labels (d L q : ℕ) := Site L q → ZMod d

/-- All slots in `[x₀,x₁) × [y₀,y₁)`. -/
def rectangle (L q x₀ x₁ y₀ y₁ : ℕ) : Region L q :=
  Finset.univ.filter fun s => x₀ ≤ s.1.val ∧ s.1.val < x₁ ∧
    y₀ ≤ s.2.1.val ∧ s.2.1.val < y₁

def regionA (L q : ℕ) : Region L q := rectangle L q L (2 * L) (2 * L) (4 * L)

def regionBLower (L q : ℕ) : Region L q := rectangle L q L (5 * L) L (2 * L)

def regionBUpper (L q : ℕ) : Region L q := rectangle L q L (5 * L) (4 * L) (5 * L)

def regionB (L q : ℕ) : Region L q := regionBLower L q ∪ regionBUpper L q

def regionC (L q : ℕ) : Region L q := rectangle L q (4 * L) (5 * L) (2 * L) (4 * L)

def regionAB (L q : ℕ) : Region L q := regionA L q ∪ regionB L q

def regionBC (L q : ℕ) : Region L q := regionB L q ∪ regionC L q

def annulus (L q : ℕ) : Region L q := regionAB L q ∪ regionC L q

variable {d p L q : ℕ}

/-- Labels that vanish on the complement of `R`. -/
def supportedIn (R : Region L q) : AddSubgroup (Labels d L q) where
  carrier := {a | ∀ s, s ∉ R → a s = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb s hs
    change a s + b s = 0
    rw [ha s hs, hb s hs, add_zero]
  neg_mem' := by
    intro a ha s hs
    change -a s = 0
    rw [ha s hs, neg_zero]

def localized (G : AddSubgroup (Labels d L q)) (R : Region L q) :
    AddSubgroup (Labels d L q) := G ⊓ supportedIn R

/-- Every check is a sum of checks supported in boxes of side at most `r`. -/
def locallyGenerated (r : ℕ) (G : AddSubgroup (Labels d L q)) : Prop :=
  AddSubgroup.closure {a ∈ G | ∃ x y : ℕ,
    a ∈ supportedIn (rectangle L q x (x + r) y (y + r))} = G

/-- Phase-fixed CSS checks. The dot product is the commutation pairing and
the cardinality condition makes their common +1 space one dimensional. -/
structure LocalCSS (d L q r : ℕ) where
  xChecks : AddSubgroup (Labels d L q)
  zChecks : AddSubgroup (Labels d L q)
  commutes : ∀ x ∈ xChecks, ∀ z ∈ zChecks, (∑ s, x s * z s) = 0
  complete : Nat.card xChecks * Nat.card zChecks = d ^ Fintype.card (Site L q)
  localX : locallyGenerated r xChecks
  localZ : locallyGenerated r zChecks

/-- Reduce the exponents modulo `p` in each slot. -/
def reduce (p L q : ℕ) : Labels (p ^ 2) L q →+ Labels p L q := by
  let f := ZMod.castHom (show p ∣ p ^ 2 from ⟨p, pow_two p⟩) (ZMod p)
  exact
    { toFun := fun a s => f (a s)
      map_zero' := funext fun _ => f.map_zero
      map_add' := fun a b => funext fun s => f.map_add (a s) (b s) }

/-- The additive inclusion `a ↦ p a mod p²`, defined on residues modulo `p`. -/
def torsionDigit (p : ℕ) : ZMod p →+ ZMod (p ^ 2) := by
  let f : ℤ →+ ZMod (p ^ 2) :=
    { toFun := fun a => (p : ZMod (p ^ 2)) * (a : ZMod (p ^ 2))
      map_zero' := by simp
      map_add' := by intro a b; simp only [Int.cast_add, mul_add] }
  refine ZMod.lift p ⟨f, ?_⟩
  change (p : ZMod (p ^ 2)) * ((p : ℤ) : ZMod (p ^ 2)) = 0
  rw [Int.cast_natCast, ← Nat.cast_mul, ← pow_two]
  exact ZMod.natCast_self (p ^ 2)

def includeTorsion (p L q : ℕ) : Labels p L q →+ Labels (p ^ 2) L q where
  toFun a s := torsionDigit p (a s)
  map_zero' := funext fun _ => (torsionDigit p).map_zero
  map_add' a b := funext fun s => (torsionDigit p).map_add (a s) (b s)

def residue (G : AddSubgroup (Labels (p ^ 2) L q)) : AddSubgroup (Labels p L q) :=
  G.map (reduce p L q)

def torsion (G : AddSubgroup (Labels (p ^ 2) L q)) : AddSubgroup (Labels p L q) :=
  G.comap (includeTorsion p L q)

/-- Residue checks with a lift supported in the same region. -/
def liftable (G : AddSubgroup (Labels (p ^ 2) L q)) (R : Region L q) :
    AddSubgroup (Labels p L q) := residue (localized G R)

/-- The restrictions on the obstruction groups for the four regions.
The three clauses express injectivity, exactness in the middle, and surjectivity. -/
def independentLiftObstructions (G : AddSubgroup (Labels (p ^ 2) L q)) : Prop :=
  let B := regionB L q
  let AB := regionAB L q
  let BC := regionBC L q
  let ABC := annulus L q
  let res := localized (residue G)
  let lifts := liftable G
  (∀ b ∈ res B, b ∈ lifts AB → b ∈ lifts BC → b ∈ lifts B) ∧
  (∀ a ∈ res AB, ∀ c ∈ res BC, a + c ∈ lifts ABC →
    ∃ b ∈ res B, a - b ∈ lifts AB ∧ c + b ∈ lifts BC) ∧
  (∀ u ∈ res ABC, ∃ a ∈ res AB, ∃ c ∈ res BC, u - (a + c) ∈ lifts ABC)

noncomputable def logCount (G : AddSubgroup (Labels d L q)) : ℝ :=
  Real.log (Nat.card G : ℝ)

/-- The exact von Neumann entropy in nats of a reduced CSS projector state. -/
noncomputable def cssEntropy (X Z : AddSubgroup (Labels d L q)) (R : Region L q) : ℝ :=
  (R.card : ℝ) * Real.log (d : ℝ) - logCount (localized X R) - logCount (localized Z R)

noncomputable def annularCMI (S : Region L q → ℝ) : ℝ :=
  S (regionAB L q) + S (regionBC L q) - S (regionB L q) - S (annulus L q)

noncomputable def residueLiftDefect (G : AddSubgroup (Labels (p ^ 2) L q))
    (R : Region L q) : ℝ :=
  logCount (localized (residue G) R) - logCount (liftable G R)

/-! ### Auxiliary lemmas for `primeSquareAnnularCMI` -/

private lemma torsionDigit_natCast (p n : ℕ) :
    torsionDigit p (n : ZMod p) = (p : ZMod (p ^ 2)) * (n : ZMod (p ^ 2)) := by
  have h : (n : ZMod p) = ((n : ℤ) : ZMod p) := by simp
  rw [h, torsionDigit, ZMod.lift_coe]
  simp

private lemma torsionDigit_eq_natCast_mul_val {p : ℕ} (a : ZMod p) [NeZero p] :
    torsionDigit p a = ((p * a.val : ℕ) : ZMod (p ^ 2)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [torsionDigit_natCast, Nat.cast_mul]

private lemma torsionDigit_injective {p : ℕ} (hp : p.Prime) :
    Function.Injective (torsionDigit p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [torsionDigit_eq_natCast_mul_val, ZMod.natCast_eq_zero_iff, pow_two] at ha
  have hdiv : p ∣ a.val := (mul_dvd_mul_iff_left hp.ne_zero).mp ha
  have hzero : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdiv a.val_lt
  rw [← ZMod.natCast_zmod_val a, hzero, Nat.cast_zero]

private lemma castHom_eq_zero_iff_mem_range_torsionDigit {p : ℕ} (hp : p.Prime)
    (x : ZMod (p ^ 2)) :
    ZMod.castHom (show p ∣ p ^ 2 from ⟨p, pow_two p⟩) (ZMod p) x = 0 ↔
      x ∈ (torsionDigit p).range := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  constructor
  · intro hx
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
    rcases hx with ⟨k, hk⟩
    refine ⟨(k : ZMod p), ?_⟩
    rw [torsionDigit_natCast, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  · rintro ⟨a, rfl⟩
    rw [torsionDigit_eq_natCast_mul_val, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private lemma includeTorsion_injective {p L q : ℕ} (hp : p.Prime) :
    Function.Injective (includeTorsion p L q) := by
  intro a b h
  funext s
  exact torsionDigit_injective hp (congrFun h s)

private lemma reduce_eq_zero_iff_mem_range_includeTorsion {p L q : ℕ} (hp : p.Prime)
    (a : Labels (p ^ 2) L q) :
    reduce p L q a = 0 ↔ a ∈ (includeTorsion p L q).range := by
  constructor
  · intro ha
    have hsite : ∀ s, ∃ b : ZMod p, torsionDigit p b = a s := fun s =>
      (castHom_eq_zero_iff_mem_range_torsionDigit hp (a s)).mp (congrFun ha s)
    choose b hb using hsite
    exact ⟨b, funext hb⟩
  · rintro ⟨b, rfl⟩
    funext s
    exact (castHom_eq_zero_iff_mem_range_torsionDigit hp _).mpr ⟨b s, rfl⟩

private lemma addSubgroup_natCard_pos {α : Type*} [AddGroup α] [Finite α]
    (H : AddSubgroup α) : 0 < Nat.card H :=
  Nat.card_pos

private lemma card_localized_eq_card_liftable_mul_card_localized_torsion
    {p L q : ℕ} (hp : p.Prime) (G : AddSubgroup (Labels (p ^ 2) L q)) (R : Region L q) :
    Nat.card (localized G R) =
      Nat.card (liftable G R) * Nat.card (localized (torsion G) R) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let φ : localized G R →+ Labels p L q := (reduce p L q).comp (localized G R).subtype
  have hrange : φ.range = liftable G R := by
    ext y
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  have hker_card : Nat.card φ.ker = Nat.card (localized (torsion G) R) := by
    symm
    let eFun : localized (torsion G) R → φ.ker := fun b =>
      ⟨⟨includeTorsion p L q b.1,
          b.2.1,
          fun s hs => by
            change torsionDigit p (b.1 s) = 0
            rw [b.2.2 s hs, (torsionDigit p).map_zero]⟩,
        (reduce_eq_zero_iff_mem_range_includeTorsion hp _).mpr ⟨b.1, rfl⟩⟩
    refine Nat.card_congr (Equiv.ofBijective eFun ⟨?_, ?_⟩)
    · intro b₁ b₂ h
      apply Subtype.ext
      exact includeTorsion_injective hp (congrArg (fun x => x.1.1) h)
    · rintro ⟨⟨a, haG, haR⟩, ha0⟩
      rcases (reduce_eq_zero_iff_mem_range_includeTorsion hp a).mp ha0 with ⟨b, rfl⟩
      have hbR : b ∈ supportedIn R := by
        intro s hs
        apply torsionDigit_injective hp
        rw [(torsionDigit p).map_zero]
        exact haR s hs
      exact ⟨⟨b, haG, hbR⟩, rfl⟩
  have hcard : Nat.card (localized G R) =
      Nat.card (localized G R ⧸ φ.ker) * Nat.card φ.ker :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  rw [hcard, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv,
    hrange, hker_card]

private lemma logCount_localized_eq {p L q : ℕ} (hp : p.Prime)
    (G : AddSubgroup (Labels (p ^ 2) L q)) (R : Region L q) :
    logCount (localized G R) =
      logCount (liftable G R) + logCount (localized (torsion G) R) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  unfold logCount
  rw [card_localized_eq_card_liftable_mul_card_localized_torsion hp G R, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr (addSubgroup_natCard_pos _).ne')
      (Nat.cast_ne_zero.mpr (addSubgroup_natCard_pos _).ne')]

private lemma supportedIn_mono {d L q : ℕ} {R₁ R₂ : Region L q} (h : R₁ ⊆ R₂) :
    (supportedIn (d := d) R₁) ≤ supportedIn R₂ :=
  fun _ ha s hs => ha s (fun hs₁ => hs (h hs₁))

private lemma localized_mono {d L q : ℕ} (G : AddSubgroup (Labels d L q))
    {R₁ R₂ : Region L q} (h : R₁ ⊆ R₂) :
    localized G R₁ ≤ localized G R₂ :=
  inf_le_inf_left G (supportedIn_mono h)

private lemma liftable_mono {p L q : ℕ} (G : AddSubgroup (Labels (p ^ 2) L q))
    {R₁ R₂ : Region L q} (h : R₁ ⊆ R₂) :
    liftable G R₁ ≤ liftable G R₂ :=
  AddSubgroup.map_mono (localized_mono G h)

private lemma liftable_le_localized_residue {p L q : ℕ}
    (G : AddSubgroup (Labels (p ^ 2) L q)) (R : Region L q) :
    liftable G R ≤ localized (residue G) R := by
  rintro _ ⟨a, ⟨haG, haR⟩, rfl⟩
  refine ⟨⟨a, haG, rfl⟩, fun s hs => ?_⟩
  change ZMod.castHom (show p ∣ p ^ 2 from ⟨p, pow_two p⟩) (ZMod p) (a s) = 0
  rw [haR s hs, map_zero]

private abbrev ObstructionGroup {p L q : ℕ}
    (G : AddSubgroup (Labels (p ^ 2) L q)) (R : Region L q) :=
  localized (residue G) R ⧸ (liftable G R).addSubgroupOf (localized (residue G) R)

private lemma residueLiftDefect_eq_log_card_obstruction {p L q : ℕ} (hp : p.Prime)
    (G : AddSubgroup (Labels (p ^ 2) L q)) (R : Region L q) :
    residueLiftDefect G R = Real.log (Nat.card (ObstructionGroup G R) : ℝ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hle : liftable G R ≤ localized (residue G) R := liftable_le_localized_residue G R
  have hcard : Nat.card (localized (residue G) R) =
      Nat.card (ObstructionGroup G R) *
        Nat.card ((liftable G R).addSubgroupOf (localized (residue G) R)) :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _
  have hsub : Nat.card ((liftable G R).addSubgroupOf (localized (residue G) R)) =
      Nat.card (liftable G R) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hsub] at hcard
  unfold residueLiftDefect logCount
  rw [hcard, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (Nat.cast_ne_zero.mpr (addSubgroup_natCard_pos _).ne')]
  ring

private def obstructionIncl {p L q : ℕ} (G : AddSubgroup (Labels (p ^ 2) L q))
    {R₁ R₂ : Region L q} (h : R₁ ⊆ R₂) :
    ObstructionGroup G R₁ →+ ObstructionGroup G R₂ :=
  QuotientAddGroup.map _ _ (AddSubgroup.inclusion (localized_mono (residue G) h))
    (fun _ hx => liftable_mono G h hx)

private lemma obstructionIncl_mk {p L q : ℕ} (G : AddSubgroup (Labels (p ^ 2) L q))
    {R₁ R₂ : Region L q} (h : R₁ ⊆ R₂) (x : localized (residue G) R₁) :
    obstructionIncl G h (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ⟨x.1, localized_mono (residue G) h x.2⟩ := rfl

private lemma obstructionIncl_comp {p L q : ℕ} (G : AddSubgroup (Labels (p ^ 2) L q))
    {R₁ R₂ R₃ : Region L q} (h₁₂ : R₁ ⊆ R₂) (h₂₃ : R₂ ⊆ R₃)
    (q : ObstructionGroup G R₁) :
    obstructionIncl G h₂₃ (obstructionIncl G h₁₂ q) =
      obstructionIncl G (h₁₂.trans h₂₃) q := by
  induction q using QuotientAddGroup.induction_on with
  | H x => rfl

private lemma annularCMI_residueLiftDefect_eq_zero {p L q : ℕ} (hp : p.Prime)
    (G : AddSubgroup (Labels (p ^ 2) L q))
    (hind : independentLiftObstructions G) :
    annularCMI (residueLiftDefect G) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases hind with ⟨hinj, hmid, hsurj⟩
  let B := regionB L q
  let AB := regionAB L q
  let BC := regionBC L q
  let ABC := annulus L q
  have hB_AB : B ⊆ AB := Finset.subset_union_right
  have hB_BC : B ⊆ BC := Finset.subset_union_left
  have hAB_ABC : AB ⊆ ABC := Finset.subset_union_left
  have hBC_ABC : BC ⊆ ABC := Finset.union_subset (hB_AB.trans hAB_ABC) Finset.subset_union_right
  let f : ObstructionGroup G B →+ ObstructionGroup G AB × ObstructionGroup G BC :=
    (obstructionIncl G hB_AB).prod (-(obstructionIncl G hB_BC))
  let g : ObstructionGroup G AB × ObstructionGroup G BC →+ ObstructionGroup G ABC :=
    (obstructionIncl G hAB_ABC).comp (AddMonoidHom.fst _ _) +
      (obstructionIncl G hBC_ABC).comp (AddMonoidHom.snd _ _)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro qb hqb
    induction qb using QuotientAddGroup.induction_on with
    | H b =>
      have h1 : obstructionIncl G hB_AB (QuotientAddGroup.mk b) = 0 :=
        congrArg Prod.fst hqb
      have h2 : -(obstructionIncl G hB_BC (QuotientAddGroup.mk b)) = 0 :=
        congrArg Prod.snd hqb
      rw [neg_eq_zero] at h2
      rw [obstructionIncl_mk, QuotientAddGroup.eq_zero_iff] at h1 h2
      rw [QuotientAddGroup.eq_zero_iff]
      exact hinj b.1 b.2 h1 h2
  have hg_surj : Function.Surjective g := by
    intro qu
    induction qu using QuotientAddGroup.induction_on with
    | H u =>
      rcases hsurj u.1 u.2 with ⟨a, ha, c, hc, hdiff⟩
      refine ⟨(QuotientAddGroup.mk ⟨a, ha⟩, QuotientAddGroup.mk ⟨c, hc⟩), ?_⟩
      change obstructionIncl G hAB_ABC (QuotientAddGroup.mk ⟨a, ha⟩) +
          obstructionIncl G hBC_ABC (QuotientAddGroup.mk ⟨c, hc⟩) =
        QuotientAddGroup.mk u
      rw [obstructionIncl_mk, obstructionIncl_mk, ← QuotientAddGroup.mk_add,
        QuotientAddGroup.eq]
      change -(a + c) + u.1 ∈ liftable G ABC
      rw [show -(a + c) + u.1 = u.1 - (a + c) by abel]
      exact hdiff
  have hfg : f.range = g.ker := by
    ext p
    rcases p with ⟨qa, qc⟩
    constructor
    · rintro ⟨qb, hqb⟩
      rw [← hqb]
      change obstructionIncl G hAB_ABC (obstructionIncl G hB_AB qb) +
        obstructionIncl G hBC_ABC (-(obstructionIncl G hB_BC qb)) = 0
      rw [map_neg, obstructionIncl_comp, obstructionIncl_comp, add_neg_cancel]
    · intro hker
      induction qa using QuotientAddGroup.induction_on with
      | H a =>
        induction qc using QuotientAddGroup.induction_on with
        | H c =>
          change obstructionIncl G hAB_ABC (QuotientAddGroup.mk a) +
            obstructionIncl G hBC_ABC (QuotientAddGroup.mk c) = 0 at hker
          rw [obstructionIncl_mk, obstructionIncl_mk, ← QuotientAddGroup.mk_add,
            QuotientAddGroup.eq_zero_iff] at hker
          rcases hmid a.1 a.2 c.1 c.2 hker with ⟨b, hb, hab, hcb⟩
          refine ⟨QuotientAddGroup.mk ⟨b, hb⟩, Prod.ext ?_ ?_⟩
          · change obstructionIncl G hB_AB (QuotientAddGroup.mk ⟨b, hb⟩) =
              QuotientAddGroup.mk a
            rw [obstructionIncl_mk, QuotientAddGroup.eq]
            change -b + a.1 ∈ liftable G AB
            rw [show -b + a.1 = a.1 - b by abel]
            exact hab
          · change -(obstructionIncl G hB_BC (QuotientAddGroup.mk ⟨b, hb⟩)) =
              QuotientAddGroup.mk c
            rw [obstructionIncl_mk, ← QuotientAddGroup.mk_neg, QuotientAddGroup.eq]
            change -(-b) + c.1 ∈ liftable G BC
            rw [show -(-b) + c.1 = c.1 + b by abel]
            exact hcb
  have hker_card : Nat.card g.ker = Nat.card (ObstructionGroup G B) := by
    rw [← hfg]
    exact Nat.card_congr (Equiv.ofInjective f hf_inj).symm
  have hrange_card : Nat.card g.range = Nat.card (ObstructionGroup G ABC) := by
    rw [AddMonoidHom.range_eq_top.mpr hg_surj]
    exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  have hcard : Nat.card (ObstructionGroup G AB) * Nat.card (ObstructionGroup G BC) =
      Nat.card (ObstructionGroup G ABC) * Nat.card (ObstructionGroup G B) := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker
    rw [Nat.card_prod] at h1
    rw [h1, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv,
      hrange_card, hker_card]
  have hlog : Real.log (Nat.card (ObstructionGroup G AB) : ℝ) +
        Real.log (Nat.card (ObstructionGroup G BC) : ℝ) =
      Real.log (Nat.card (ObstructionGroup G ABC) : ℝ) +
        Real.log (Nat.card (ObstructionGroup G B) : ℝ) := by
    have hcast : ((Nat.card (ObstructionGroup G AB) : ℝ) *
        (Nat.card (ObstructionGroup G BC) : ℝ)) =
      (Nat.card (ObstructionGroup G ABC) : ℝ) * (Nat.card (ObstructionGroup G B) : ℝ) := by
      exact_mod_cast hcard
    have hlogeq := congrArg Real.log hcast
    rwa [Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
          (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
        Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
          (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at hlogeq
  unfold annularCMI
  rw [residueLiftDefect_eq_log_card_obstruction hp G AB,
      residueLiftDefect_eq_log_card_obstruction hp G BC,
      residueLiftDefect_eq_log_card_obstruction hp G B,
      residueLiftDefect_eq_log_card_obstruction hp G ABC]
  linarith

private lemma cssEntropy_primeSquare_decomp {p L q : ℕ} (hp : p.Prime)
    (X Z : AddSubgroup (Labels (p ^ 2) L q)) (R : Region L q) :
    cssEntropy X Z R =
      cssEntropy (residue X) (torsion Z) R +
        cssEntropy (torsion X) (residue Z) R +
        (residueLiftDefect X R + residueLiftDefect Z R) := by
  unfold cssEntropy residueLiftDefect
  have hlogp : Real.log ((p ^ 2 : ℕ) : ℝ) = Real.log (p : ℝ) + Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    ring
  rw [hlogp, logCount_localized_eq hp X R, logCount_localized_eq hp Z R]
  ring

end PC000257

open PC000257

/-- Exact finite CMI transfer across the two prime layers, with a regional
lift-defect term and a criterion under which that term cancels. -/
theorem primeSquareAnnularCMI {p L q r : ℕ}
    (hp : p.Prime) (hr : 1 ≤ r) (hL : r ≤ L) (hq : 0 < q)
    (code : LocalCSS (p ^ 2) L q r) :
    let X := code.xChecks
    let Z := code.zChecks
    let I := annularCMI (cssEntropy X Z)
    let I₁ := annularCMI (cssEntropy (residue X) (torsion Z))
    let I₂ := annularCMI (cssEntropy (torsion X) (residue Z))
    I = I₁ + I₂ + annularCMI (fun R => residueLiftDefect X R + residueLiftDefect Z R) ∧
    (independentLiftObstructions X → independentLiftObstructions Z → I = I₁ + I₂) := by
  intro X Z I I₁ I₂
  have hdecomp : I = I₁ + I₂ +
      annularCMI (fun R => residueLiftDefect X R + residueLiftDefect Z R) := by
    change annularCMI (cssEntropy X Z) =
      annularCMI (cssEntropy (residue X) (torsion Z)) +
        annularCMI (cssEntropy (torsion X) (residue Z)) +
        annularCMI (fun R => residueLiftDefect X R + residueLiftDefect Z R)
    unfold annularCMI
    rw [cssEntropy_primeSquare_decomp hp X Z (regionAB L q),
        cssEntropy_primeSquare_decomp hp X Z (regionBC L q),
        cssEntropy_primeSquare_decomp hp X Z (regionB L q),
        cssEntropy_primeSquare_decomp hp X Z (annulus L q)]
    ring
  refine ⟨hdecomp, fun hX hZ => ?_⟩
  rw [hdecomp]
  have hzero : annularCMI (fun R => residueLiftDefect X R + residueLiftDefect Z R) = 0 := by
    have hsplit : annularCMI (fun R => residueLiftDefect X R + residueLiftDefect Z R) =
        annularCMI (residueLiftDefect X) + annularCMI (residueLiftDefect Z) := by
      unfold annularCMI
      ring
    rw [hsplit, annularCMI_residueLiftDefect_eq_zero hp X hX,
        annularCMI_residueLiftDefect_eq_zero hp Z hZ, add_zero]
  rw [hzero, add_zero]
