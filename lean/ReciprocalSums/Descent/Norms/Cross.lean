import ReciprocalSums.Descent.Norms.Transfer
import ReciprocalSums.Descent.Norms.Pass

/-! The rotations used to lower-bound the *relative* degree fix not just
one old sheet but every positive divisor of an arbitrary odd tame level.
After exchanging its new edge, each old coordinate stays in the image
of the old unramified cusp ring. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Spoke
open Polynomial
open scoped Classical
local notation "k" => ZMod 2
local notation "BP" => Polynomial (Polynomial (ZMod 2))
local notation "C₂" => AlgebraicClosure (ZMod 2)
local notation "T" => PowerSeries (AlgebraicClosure (ZMod 2))
variable {r n w d : ℕ} {H : BP} {L : Type} [Field L]

theorem modular (hr : r.Prime) (ho : Odd r) : ∃ H, Equation r H := by
  letI : Fact r.Prime := ⟨hr⟩
  obtain ⟨_,he,_⟩ := Sheet.integral hr ho
  exact ⟨_,he⟩

theorem angular (r : ℕ) (ho : Odd r) : ∃ ζ : C₂, IsPrimitiveRoot ζ r := by
  letI : NeZero (r:k) := ⟨(ZMod.natCast_eq_one_iff_odd.mpr ho).trans_ne one_ne_zero⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot C₂ r

theorem Equation.along (e : Equation r H) (i j : T →+* L)
    (hi : Function.Injective i) (hn : n≠0) (hw : w≠0)
    {a : C₂} (ha : a≠0)
    (h : j (seed w 1) = i (seed (n*r) a)) :
    ∃ l b, l ≠ (0:ℕ) ∧ b ≠ (0:C₂) ∧
      j (seed (w*r) 1) = i (seed (n*l) b) := by
  obtain ⟨ζ,hζ⟩ := angular r e.odd
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq a e.prime.pos
  have hu' : u≠0 := fun he => ha (hu.symm.trans (by rw [he,zero_pow e.prime.ne_zero]))
  let f := i.comp (clock n hn u)
  let g := j.comp (clock w hw 1)
  have hf : Function.Injective f := hi.comp (clock_inj _ hu')
  have ht : g.comp (emb.comp (spec reducedJ))=f.comp (emb.comp (spec (col r))) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simp only [g,f,RingHom.comp_apply,spec_X,clock_base hn e.prime.ne_zero,hu]
    change j (clock w hw 1 (emb reducedJ)) = _
    rw [←h,seed,dite_eq_left hw]
  have hz : (H.map (f.comp (emb.comp (spec (col r))))).eval (j (seed (w*r) 1))=0 := by
    rw [←ht,←show g (emb (col r)) = j (seed (w*r) 1) by
      rw [show g=j.comp _ from rfl,RingHom.comp_apply,clock_base hw e.prime.ne_zero,one_pow],
      ←Polynomial.map_map,eval_map,eval₂_at_apply,
      ←Polynomial.map_map,eval_map,eval₂_at_apply,eval_map]
    change g (emb (pair reducedJ (col r) H)) = _
    rw [e.down,map_zero,map_zero]
  obtain ⟨t,ht⟩ := (e.classify f hf hζ _).mp hz
  cases t with
  | none =>
    refine ⟨r^2,u^(r^2),pow_ne_zero _ e.prime.ne_zero,pow_ne_zero _ hu',?_⟩
    rw [ht,route,show f=i.comp _ from rfl,RingHom.comp_apply,
      clock_base hn (pow_ne_zero _ e.prime.ne_zero)]
  | some l =>
    refine ⟨1,u*ζ^l.val,one_ne_zero,mul_ne_zero hu' (pow_ne_zero _ (hζ.ne_zero e.prime.ne_zero)),?_⟩
    rw [mul_one,ht,route,show f=i.comp _ from rfl,RingHom.comp_apply,clock_rot]

theorem odd_nz (h : Odd n) : n≠0 := by
  obtain ⟨l,hl⟩ := h
  omega

theorem relay (i j : T →+* L) (hi : Function.Injective i) (hn : n≠0) (hw : w≠0)
    (hdo : Odd d) {a : C₂} (ha : a≠0)
    (h : j (seed w 1)=i (seed (n*d) a)) :
    ∃ l b, l ≠ (0:ℕ) ∧ b ≠ (0:C₂) ∧
      j (seed (w*d) 1) = i (seed (n*l) b) := by
  induction d using Nat.strong_induction_on generalizing w n a with
  | ind d ih =>
    by_cases hd : d=1
    · rw [hd,mul_one] at h ⊢
      exact ⟨1,a,one_ne_zero,ha,by rwa [mul_one]⟩
    have hd0 : d≠0 := odd_nz hdo
    obtain ⟨s,hs,hsd⟩ := Nat.exists_prime_and_dvd hd
    obtain ⟨t,ht⟩ := hsd
    have ht0 : t≠0 := right_ne_zero_of_mul (ht ▸ hd0)
    have hst : Odd s ∧ Odd t := Nat.odd_mul.mp (ht ▸ hdo)
    have hlt : t<d := by rw [ht]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero ht0) hs.one_lt
    obtain ⟨E,he⟩ := modular hs hst.1
    rw [ht,mul_comm s t,←mul_assoc] at h
    obtain ⟨u,hk,hk0,hk',hu⟩ := he.along i j hi (mul_ne_zero hn ht0) hw ha h
    rw [mul_right_comm n t u] at hu
    obtain ⟨l,b,hl,hb,hv⟩ := ih t hlt (mul_ne_zero hn hk0)
      (mul_ne_zero hw hs.ne_zero) hst.2 hk' hu
    exact ⟨u*l,b,mul_ne_zero hk0 hl,hb,by rw [ht,←mul_assoc w,←mul_assoc n];exact hv⟩

def paired (ζ : C₂) (i j : T →+* L) : Subring T where
  carrier := {x | PowerSeries.rescale ζ x=x ∧
    ∃ b, PowerSeries.rescale ζ b=b ∧ i b=j x}
  zero_mem' := ⟨map_zero _,0,map_zero _,by rw [map_zero,map_zero]⟩
  one_mem' := ⟨map_one _,1,map_one _,by rw [map_one,map_one]⟩
  add_mem' := by
    rintro x y ⟨hx,a,ha,ha'⟩ ⟨hy,b,hb,hb'⟩
    exact ⟨by rw [map_add,hx,hy],a+b,by rw [map_add,ha,hb],by rw [map_add,ha',hb',map_add]⟩
  neg_mem' := by
    rintro x ⟨hx,a,ha,ha'⟩
    exact ⟨by rw [map_neg,hx],-a,by rw [map_neg,ha],by rw [map_neg,ha',map_neg]⟩
  mul_mem' := by
    rintro x y ⟨hx,a,ha,ha'⟩ ⟨hy,b,hb,hb'⟩
    exact ⟨by rw [map_mul,hx,hy],a*b,by rw [map_mul,ha,hb],by rw [map_mul,ha',hb',map_mul]⟩

def old (n r : ℕ) : Subring T :=
  Subring.closure {x | ∃ d : ℕ, d∣n ∧ x=seed (r*d) 1}

theorem paired_old (i j : T →+* L) (hi : Function.Injective i) (hn : n≠0)
    (ho : Odd n) (hr : r.Prime) {ζ : C₂} (hζ : IsPrimitiveRoot ζ r)
    (hmid : i (seed (n*r) 1)=j (seed (n*r) 1)) :
    old n r ≤ (paired ζ i j).comap (clock n hn 1) := by
  apply Subring.closure_le.mpr
  rintro x ⟨d,hd,rfl⟩
  have hd0 := ne_zero_of_dvd_ne_zero hn hd
  change clock n hn 1 (seed (r*d) 1) ∈ paired ζ i j
  rw [seed_clock hn (mul_ne_zero hr.ne_zero hd0),one_pow,mul_one,←mul_assoc]
  have hfix {n : ℕ} (h : r∣n) (b : C₂) : PowerSeries.rescale ζ (seed n b)=seed n b := by
    rw [seed_rescale,(hζ.pow_eq_one_iff_dvd _).mpr h,mul_one]
  obtain ⟨s,hs⟩ := hd
  have hs0 : s≠0 := right_ne_zero_of_mul (hs ▸ hn)
  have hl : j (seed (n*r) 1) = i (seed (r*s*d) 1) := by
    rw [←hmid,show r*s*d=n*r by rw [hs]; ring]
  obtain ⟨l,b,hl',hb,hb'⟩ := relay i j hi (mul_ne_zero hr.ne_zero hs0)
    (mul_ne_zero hn hr.ne_zero) (Nat.odd_mul.mp (hs ▸ ho)).1 one_ne_zero hl
  refine ⟨hfix (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,_,hfix ?_ _,hb'.symm⟩
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem relative (hr : r.Prime) (ho : Odd r) (hno : Odd n) (hc : ¬r∣n)
    {p : T[X]} (hp : p≠0) (he : p.eval (seed 1 1)=0)
    (h : ∀ t, p.coeff t ∈ old n r) : r+1≤p.natDegree := by
  have hn := odd_nz hno
  obtain ⟨H,e⟩ := modular hr ho
  obtain ⟨L,hL,i,j,hi,hj,hm,ht⟩ := e.exchange hn
  letI := hL
  obtain ⟨ζ,hζ⟩ := angular r ho
  let f := clock n hn 1
  have hf : Function.Injective f := clock_inj hn one_ne_zero
  have hu : ∀ t, (p.map f).coeff t∈paired ζ i j := by
    intro t
    rw [coeff_map]
    exact paired_old i j hi hn hno hr hζ hm (h t)
  have hz : (p.map f).eval (seed n 1)=0 := by
    rw [←show f (seed 1 1)=seed n 1 by
      rw [show f=clock n hn 1 from rfl,seed_clock hn one_ne_zero,mul_one,one_pow,mul_one],
      eval_map,eval₂_at_apply,he,map_zero]
  exact le_trans (e.fresh i j hi hj hn hc hζ hm ht
    (mt (Polynomial.map_eq_zero_iff hf).mp hp) hz (fun t => (hu t).1) (fun t => (hu t).2))
    natDegree_map_le

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Spoke
