import ReciprocalSums.Modularity.EconomicalC
import ReciprocalSums.Modularity.TrueOddB
import Mathlib.NumberTheory.DirichletCharacter.Basic
import ReciprocalSums.PrincipalSeries.Join

/-! Exact odd local factors of the original Legendre model, including
denominators. No ordinary or strong modularity theorem enters. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Spot
open ReciprocalSums.EllipticCurves.Loom.Jacobi.Lens ReciprocalSums.EllipticCurves.TateImage CM.QSeries WeierstrassCurve
open ReciprocalSums.EulerFactors.EC ReciprocalSums.WeilPairing.FixedOdd
open scoped Classical
variable {m : ℚ} {p : ℕ} [hp : Fact p.Prime]

def pairAt (m : ℚ) (p : ℕ) [Fact p.Prime] : ℤ × ℤ :=
  localPair ℤ_[p] ((E m).baseChange ℚ_[p])

lemma reduced {M : WeierstrassCurve ℤ_[p]} (hm : m ≠ 0) (hl : m ≠ 1)
    (h : IsModel ((E m).baseChange ℚ_[p]) M) :
    pairAt m p = redPair (M.map PadicInt.toZMod) := by
  have := ReciprocalSums.EllipticCurves.elliptic hm hl
  have : ((E m).baseChange ℚ_[p]).IsElliptic := by
    change (WeierstrassCurve.map (E m) (algebraMap ℚ ℚ_[p])).IsElliptic
    infer_instance
  unfold pairAt
  rw [h.localPair_eq, ← redPair_equiv _ PadicInt.residueField, WeierstrassCurve.map_map,
    ← PadicInt.toZMod_eq_residueField_comp_residue]

lemma sixteen (ho : p ≠ 2) : (16 : ZMod p) ≠ 0 := by
  have he : ¬p∣2 := mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
  have ht : (2:ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 2 p).mp he
  rw [show (16:ZMod p) = 2^4 by norm_num]
  exact pow_ne_zero _ ht

lemma unscaled (hd : ¬p∣m.den) :
    ∃ u : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] u = algebraMap ℚ ℚ_[p] m ∧
      PadicInt.toZMod u = muBar m p := by
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp (unit_local hd)
  let u : ℤ_[p] := m.num*z
  have hu : u*m.den=(m.num:ℤ_[p]) := by unfold u; rw [mul_assoc,mul_comm z,hz,mul_one]
  refine ⟨u,?_,?_⟩
  · have he : algebraMap ℚ ℚ_[p] m = (m.num:ℚ_[p])/(m.den:ℚ_[p]) := by
      simpa only [map_div₀,map_intCast,map_natCast] using
        (congrArg (algebraMap ℚ ℚ_[p]) m.num_div_den).symm
    rw [he,eq_div_iff (Nat.cast_ne_zero.mpr m.den_ne_zero)]
    simpa only [map_mul,map_natCast,map_intCast] using congrArg (algebraMap ℤ_[p] ℚ_[p]) hu
  · have h₀ : (m.den:ZMod p) ≠ 0 := mt (CharP.cast_eq_zero_iff (ZMod p) p _).mp hd
    exact (eq_div_iff h₀).mpr (by
      simpa only [map_mul,map_natCast,map_intCast] using congrArg PadicInt.toZMod hu)

lemma unit_of_bar {u : ℤ_[p]} (h : PadicInt.toZMod u ≠ 0) : IsUnit u := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  intro he
  apply h
  rw [PadicInt.toZMod_eq_residueField_comp_residue,RingHom.comp_apply,he,map_zero]

lemma c4_node {u : ZMod p} (h : u = 0 ∨ u = 1) : (E u).c₄ = 16 := by
  rcases h with rfl | rfl <;> simp only [E,c₄,b₂,b₄] <;> ring

lemma integral_pair (hm : m ≠ 0) (hl : m ≠ 1) (ho : p ≠ 2) (hd : ¬p∣m.den) :
    pairAt m p = redPair (E (muBar m p)) := by
  obtain ⟨u,hu,hr⟩ := unscaled hd
  let M : WeierstrassCurve ℤ_[p] := ⟨0,-(1+u),0,u,0⟩
  have he : M.map PadicInt.toZMod = E (muBar m p) := by
    simp [M,E,WeierstrassCurve.map,hr]
  rw [← he]
  apply reduced hm hl
  refine ⟨⟨1, ?_⟩,economical_of_semistable _ ?_⟩
  · rw [one_smul]
    symm
    simpa [M,E,WeierstrassCurve.map,baseChange] using hu
  · by_cases hb : p∣bad m
    · right
      apply unit_of_bar
      rw [← WeierstrassCurve.map_c₄,he,c4_node ((nodes ho hd).mp hb)]
      exact sixteen ho
    · left
      apply unit_of_bar
      rw [← WeierstrassCurve.map_Δ,he]
      exact smooth_reduction hb

lemma nodal_pair (ho : p ≠ 2) {u : ZMod p} (h : u=0 ∨ u=1) :
    redPair (E u) = (naked u, 0) := by
  have hs : (E u).c₄ ≠ 0 := (c4_node h).trans_ne (sixteen ho)
  have hn : (E u).Δ = 0 := by
    rw [ReciprocalSums.EllipticCurves.discriminant]
    rcases h with rfl | rfl <;> simp
  rw [redPair, ite_eq_right (not_not.mpr hn), ite_eq_left hs, tangentPoly_splits _ hs]
  rcases h with rfl | rfl
  · have he (r : ZMod p) : (tangentPoly (E (0:ZMod p))).eval r = 16*(r^2+1) := by
      simp only [tangentPoly, Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, E,c₄,b₂,b₄,b₆]
      ring
    have hiff : (∃ r, (tangentPoly (E (0:ZMod p))).eval r = 0) ↔ IsSquare (-1:ZMod p) := by
      constructor
      · rintro ⟨r,hr⟩
        rw [he] at hr
        have hr' := (mul_eq_zero.mp hr).resolve_left (sixteen ho)
        exact ⟨r,by linear_combination -hr'⟩
      · rintro ⟨r,hr⟩
        refine ⟨r,?_⟩
        rw [he,pow_two,← hr, neg_add_cancel,mul_zero]
    rw [naked_zero ho,hiff]
    split
    · rename_i hx
      rw [(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hx]
    · rename_i hx
      rw [quadraticChar_neg_one_iff_not_isSquare.mpr hx]
  · have he : (∃ r, (tangentPoly (E (1:ZMod p))).eval r = 0) := by
      refine ⟨1,?_⟩
      simp only [tangentPoly, Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, E,c₄,b₂,b₄,b₆]
      ring
    rw [ite_eq_left he, naked_one ho]

/-- A coefficient with valuation exactly 2 cannot survive an integral
change of scale by p in weight 4. -/
lemma cheap_c4 {M : WeierstrassCurve ℤ_[p]} {b : ℤ_[p]}
    (hb : IsUnit b) (hc : M.c₄ = (p:ℤ_[p])^2*b) : Economical ℚ_[p] M := by
  intro v N he
  by_cases hu : 1 ≤ ‖(v.u:ℚ_[p])‖
  · have hinv : ‖((v.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 := by
      rw [Units.val_inv_eq_inv_val, norm_inv]
      exact inv_le_one_of_one_le₀ hu
    exact ⟨⟨_,hinv⟩,rfl⟩
  have hl : ‖(v.u:ℚ_[p])‖ ≤ ‖(p:ℚ_[p])‖ := by
    simpa only [zero_sub, zpow_neg, zpow_one,Padic.norm_p] using
      (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (v.u:ℚ_[p]) 0).mp
        (by rw [zpow_zero]; exact lt_of_not_ge hu)
  have hrev : v⁻¹ • N.map (algebraMap ℤ_[p] ℚ_[p]) =
      M.map (algebraMap ℤ_[p] ℚ_[p]) := by rw [← he,inv_smul_smul]
  have hc' := congrArg WeierstrassCurve.c₄ hrev
  simp only [variableChange_c₄,VariableChange.inv_def,inv_inv,
    WeierstrassCurve.map_c₄,PadicInt.algebraMap_apply] at hc'
  have hnorm := congrArg norm hc'
  simp only [norm_mul,norm_pow,PadicInt.norm_coe,hc,PadicInt.isUnit_iff.mp hb,
    mul_one,PadicInt.norm_p] at hnorm
  rw [← (Padic.norm_p (p:=p))] at hnorm
  have hpn : 0 < ‖(p:ℚ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hlt : ‖(p:ℚ_[p])‖^4 < ‖(p:ℚ_[p])‖^2 :=
    pow_right_strictAnti₀ hpn Padic.norm_p_lt_one (by decide : 2 < (4:ℕ))
  exfalso
  apply not_le_of_gt hlt
  calc
    _ = ‖(v.u:ℚ_[p])‖^4 * ‖N.c₄‖ := hnorm.symm
    _ ≤ ‖(v.u:ℚ_[p])‖^4 := mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hl _

lemma pole_pair (hm : m ≠ 0) (hl : m ≠ 1) (ho : p ≠ 2)
    (hval : (m:ℚ_[p]).valuation = -1) : pairAt m p = (0,0) := by
  have hpm : ‖(p:ℚ_[p])*(m:ℚ_[p])‖ = 1 := by
    rw [norm_mul,Padic.norm_p,Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hm),
      hval,neg_neg,zpow_one,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
  let u : ℤ_[p] := ⟨(p:ℚ_[p])*(m:ℚ_[p]),hpm.le⟩
  have hu : IsUnit u := PadicInt.isUnit_iff.mpr hpm
  have hur : PadicInt.toZMod u ≠ 0 := (hu.map PadicInt.toZMod).ne_zero
  let M : WeierstrassCurve ℤ_[p] := ⟨0,-(p:ℤ_[p])*(p+u),0,(p:ℤ_[p])^3*u,0⟩
  let b : ℤ_[p] := 16*((p:ℤ_[p])^2-p*u+u^2)
  have hb : IsUnit b := by
    apply unit_of_bar
    simp only [b,map_mul,map_ofNat,map_add,map_sub,map_natCast,map_pow,CharP.cast_eq_zero,
      zero_pow (by decide : (2:ℕ)≠0),zero_mul,sub_zero,zero_add]
    exact mul_ne_zero (sixteen ho) (pow_ne_zero _ hur)
  have hc : M.c₄ = (p:ℤ_[p])^2*b := by
    simp only [M,c₄,b₂,b₄,b]
    ring
  have hM : IsModel ((E m).baseChange ℚ_[p]) M := by
    refine ⟨?_, cheap_c4 hb hc⟩
    let t : ℚ_[p]ˣ := Units.mk0 (p:ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    let v : VariableChange ℚ_[p] := ⟨t⁻¹,0,0,0⟩
    refine ⟨v, ?_⟩
    have hu' : algebraMap ℤ_[p] ℚ_[p] u = (p:ℚ_[p])*(m:ℚ_[p]) := rfl
    have hcast : algebraMap ℚ ℚ_[p] m = (m:ℚ_[p]) := by
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℚ_[p]) m
    ext <;> simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆, E, M, WeierstrassCurve.map, baseChange,
      v, inv_inv,t, Units.val_mk0, map_zero,map_one,map_neg,map_mul,map_natCast,map_add,
      map_pow,hu',hcast] <;> ring
  rw [reduced hm hl hM]
  have hr : M.map PadicInt.toZMod = ⟨0,0,0,0,0⟩ := by
    simp [M,WeierstrassCurve.map]
  rw [hr]
  simp [redPair,WeierstrassCurve.Δ,c₄,b₂,b₄,b₆,b₈]

theorem pair_exact {k : ℕ} {ε : ℚ} (s : Sample k ε m) (ho : p ≠ 2) :
    pairAt m p = if p ∣ bad m then (residue m p,0) else (aprime m p,(p:ℤ)) := by
  have hm := s.gates.1.ne'
  have hl := s.gates.2.1.ne
  by_cases hd : p∣m.den
  · obtain ⟨R,M,k',d,r,q,Q,a,b,X,Y,U,V,W,plan,sel,hy,hmark,rfl⟩ := s
    have fr := (sel.input plan hy hmark).f
    rw [(frame_fraction fr).2,hp.out.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp.out fr.up,
      Nat.prime_dvd_prime_iff_eq hp.out fr.vp] at hd
    obtain ⟨ht,hb⟩ := pole_zero fr hd
    rw [ite_eq_left hb,ht,pole_pair hm hl ho]
    rw [Padic.valuation_ratCast]
    exact fr.places.pole p hd
  rw [integral_pair hm hl ho hd]
  split
  · rename_i hb
    rw [nodal_pair ho ((nodes ho hd).mp hb),nodes_at ho hd hb,residue_true]
  · rename_i hb
    rw [redPair,ite_eq_left (smooth_reduction hb),aprime,dite_eq_left hp.out,Nat.card_zmod]; rfl

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Spot

end

/-! At *all* odd indices the genuine elliptic L-series agrees with the
required Euler table of the same sample. The existence of a matched cusp
form is left as an explicit premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Spot
open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Center.Receiver.CM CM.QSeries ReciprocalSums.EulerFactors ReciprocalSums.ComplexMultiplication.Analytic
open WeierstrassCurve ModularForm CongruenceSubgroup UpperHalfPlane PeriodPair
open scoped Classical ModularForm MatrixGroups
variable {m ε : ℚ} {p k : ℕ} {L : PeriodPair} {α β : ℂ}

local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

lemma euler_good (m : ℚ) (p : ℕ) :
    ∀ n : ℕ, eulerCoeff (aprime m p) (p:ℤ) n = localCoeff m p n
  | 0 => by rw [eulerCoeff_zero,localCoeff]
  | 1 => by rw [eulerCoeff_one,localCoeff]
  | n+2 => by rw [eulerCoeff_add_two,localCoeff,euler_good m p (n+1),euler_good m p n]

lemma euler_bad (a : ℤ) : ∀ n : ℕ, eulerCoeff a 0 n = a^n
  | 0 => by rw [eulerCoeff_zero,pow_zero]
  | 1 => by rw [eulerCoeff_one,pow_one]
  | n+2 => by rw [eulerCoeff_add_two, zero_mul, sub_zero, euler_bad a (n+1), ← pow_succ']

theorem factor_exact (s : Sample k ε m) (q : Nat.Primes) (ho : q.val ≠ 2) (n : ℕ) :
    eulerCoeff (EC.pair (E m) q).1 (EC.pair (E m) q).2 n =
      factor m (bad m) (residue m) q.val n := by
  have he : EC.pair (E m) q = pairAt m q.val := rfl
  rw [he,pair_exact s ho,factor]
  split
  · exact euler_bad _ _
  · exact euler_good _ _ _

theorem L_odd (s : Sample k ε m) {n : ℕ} (hn : Odd n) :
    (E m).LFunction n = QSeries.a m (bad m) (residue m) n := by
  have := ReciprocalSums.EllipticCurves.elliptic s.gates.1.ne' s.gates.2.1.ne
  have hn' : n ≠ 0 := by obtain ⟨r,hr⟩:=hn;omega
  rw [EC.LFunction_eq,euler_prod _ _ hn',QSeries.a,ite_eq_right hn',
    ← prod_eulerSupport n (fun p => factor m (bad m) (residue m) p (n.factorization p))]
  refine Finset.prod_congr rfl fun q hq => factor_exact s q ?_ _
  intro ht
  have hd := (Nat.mem_primeFactors.mp (Finset.mem_subtype.mp hq)).2.1
  rw [ht] at hd
  exact Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr hd)

/-- Projection of modularity ModularityTheorem to the single given Legendre
equation. Newness, Hecke relations, even coefficients, twists and any
choice of a period, lattice or common denominator are unnecessary. -/
def OddL (m : ℚ) : Prop :=
  ∃ (M : ℕ) (g : CuspForm (Gamma1 M) 2), 0 < M ∧
    (∀ γ : SL(2,ℤ), γ ∈ Gamma0 M →
      (g:ℍ→ℂ) ∣[(2:ℤ)] γ = (1 : DirichletCharacter ℂ M) (γ 1 1) • (g:ℍ→ℂ)) ∧
    ∀ n : ℕ, Odd n → (qExpansion 1 (g:ℍ→ℂ)).coeff n = ((E m).LFunction n : ℂ)

theorem OddL.form (h : OddL m) (s : Sample k ε m) : Redeem.OddForm m := by
  obtain ⟨M,g,hM,hg,ht⟩ := h
  have : NeZero M := ⟨hM.ne'⟩
  refine ⟨M,g,hM,?_,fun n hn => ?_⟩
  · intro γ hγ
    have hu : IsUnit (γ 1 1:ZMod M) :=
      (Group.isUnit (⟨γ,hγ⟩ : Gamma0 M)).map (Gamma0Map M)
    rw [hg γ hγ,MulChar.one_apply hu,one_smul]
  · rw [ht n hn, L_odd s hn]

/-- On the *same* sample the two predicates are equivalent.  In particular
this translation cannot by itself improve a cofinite matching. -/
theorem odd_iff (s : Sample k ε m) : OddL m ↔ Redeem.OddForm m := by
  refine ⟨fun h => h.form s, ?_⟩
  rintro ⟨M,g,hM,hg,ht⟩
  have : NeZero M := ⟨hM.ne'⟩
  refine ⟨M,g,hM,?_,fun n hn => ?_⟩
  · intro γ hγ
    have hu : IsUnit (γ 1 1:ZMod M) :=
      (Group.isUnit (⟨γ,hγ⟩ : Gamma0 M)).map (Gamma0Map M)
    rw [hg γ hγ,MulChar.one_apply hu,one_smul]
  · rw [ht n hn, L_odd s hn]

theorem OddL.narrow (h : OddL m) (s : Sample k ε m)
    (P : ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (hm : WP.lam L α β = (m:ℂ)) :
    Narrow P m := Redeem.form_narrow P s hm (h.form s)

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Spot

end
