import DotsWeilChange

/- Red 175 / DotsWeilBlock: static source joined before first elaboration. -/
/-! Finite signed rows, retaining a single common U cut. We take the
ambient group of all rows here; the anti-sign is used only later. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsWeil.Moving
open DotsCT DotsCT.Bank DotsCT.OddBound AstraSelmer DotsCurve DotsCurve.Tower
open DotsCT.Tame Clock Descent Filter Finset
open scoped Classical Topology
variable {r d n e:ℕ} [hr:Fact r.Prime]
variable {K:Type} [Field K] [CharZero K] {m:K} {b:Γ K→Circle d} {t s:Γ K→ℕ}

def block (m:K) (d n e:ℕ) : AddSubgroup (Circle d→ℕ→Geom m) where
  carrier:={x | ∀j,Fit n e (x j)}
  zero_mem':=fun _=>Fit.zero
  add_mem' {x y} hx hy:=fun j=>(hx j).add (hy j)
  neg_mem' {x} hx:=by
    intro j
    simpa only [Pi.neg_apply,zero_sub] using (Fit.zero (n:=n) (e:=e)).sub (hx j)

lemma block_mem (x:block m d n e) (j:Circle d) : Fit n e (x.val j):=x.property j

theorem finite_block (hm:m≠0) (hl:m≠1) (d n e:ℕ):Finite (block m d n e):=by
  letI:=finite_vectors hm hl e
  let f:block m d n e→Circle d→Fin n→Vect m e:=
    fun x j i=>⟨x.val j i.val,(block_mem x j).kill _⟩
  refine Finite.of_injective f ?_
  intro x y h
  apply Subtype.ext
  funext j i
  by_cases hi:i<n
  · exact congrArg Subtype.val (congrFun (congrFun h j) ⟨i,hi⟩)
  rw [(block_mem x j).tail _ (le_of_not_gt hi),(block_mem y j).tail _ (le_of_not_gt hi)]

lemma block_kill (x:block m d n e) : (2:ℕ)^e • x=0:=by
  apply Subtype.ext
  funext j i
  exact (block_mem x j).kill i

lemma block_loc {X:Type} [TopologicalSpace X] (f:X→block m d n e)
    (h:∀j i,Loc fun x=>(f x).val j i) : Loc f:=by
  intro x
  filter_upwards [eventually_all.mpr (fun j:Circle d=>
    eventually_all.mpr (fun i:Fin n=>h j i.val x))] with y hy
  apply Subtype.ext
  funext j i
  by_cases hi:i<n
  · exact hy j ⟨i,hi⟩
  rw [(block_mem (f y) j).tail _ (le_of_not_gt hi),(block_mem (f x) j).tail _ (le_of_not_gt hi)]

lemma tagzero (hs:Dual ⊤ t s n e) : (2:ℕ)^(e+n)∣s 1:=by
  have h:=hs.comp 1 trivial 1 trivial
  rw [one_mul,←ZMod.natCast_eq_natCast_iff,Nat.cast_add] at h
  rw [←ZMod.natCast_eq_zero_iff]
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma tagpowers (hs:Dual ⊤ t s n e) (g:Γ K) (i:ℕ) :
    s (g^i)≡i*s g [MOD 2^(e+n)]:=by
  induction i with
  | zero=>rw [pow_zero,zero_mul,Nat.modEq_zero_iff_dvd];exact tagzero hs
  | succ i ih=>
    rw [pow_succ,Nat.succ_mul]
    exact (hs.comp _ trivial _ trivial).trans (ih.add_right _)

def wind (m:K) (hb:Sweep ⊤ b) (hs:Dual ⊤ t s n e) :
    Γ K→*AddMonoid.End (block m d n e) where
  toFun g:=AddMonoidHom.mk'
    (fun x:block m d n e=>⟨fun j=>skew m s n g (x.val (j+b g)),fun j=>
      (block_mem x _).skewed _ _⟩) (fun x y=>Subtype.ext
      (funext fun j=>map_add (skew m s n g) (x.val (j+b g)) (y.val (j+b g))))
  map_one':=by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    funext j
    change skew m s n 1 (x.val (j+b 1))=x.val j
    rw [hb.one,add_zero,skew_turn,turn_period ((block_mem x j).twist 1) (tagzero hs)]
    exact funext fun i=>act_one _
  map_mul' g f:=by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    funext j
    change skew m s n (g*f) (x.val (j+b (g*f)))=
      skew m s n g (skew m s n f (x.val (j+b g+b f)))
    rw [hb.comp _ trivial _ trivial,←add_assoc,hs.multiply trivial trivial (block_mem x _)]

lemma wind_apply (hb:Sweep ⊤ b) (hs:Dual ⊤ t s n e)
    (g:Γ K) (x:block m d n e) (j:Circle d) :
    (wind m hb hs g x).val j=skew m s n g (x.val (j+b g)):=rfl

theorem wind_loc (hb:Sweep ⊤ b) (hs:Dual ⊤ t s n e)
    (x:block m d n e) : Loc (fun g=>wind m hb hs g x):=by
  apply block_loc
  intro j i
  have hu (l:ℕ):Loc (fun g=>x.val (j+b g) l):=fun g=>(hb.loc g).mono
    fun f hf=>congrArg (fun u=>x.val (j+u) l) hf
  exact loc_skew (g:=fun g=>g) (f:=fun g=>x.val (j+b g)) continuous_id hs.loc hu n i

end DotsWeil.Moving
#print axioms DotsWeil.Moving.finite_block
#print axioms DotsWeil.Moving.block_loc
#print axioms DotsWeil.Moving.wind_apply
#print axioms DotsWeil.Moving.wind_loc
end

/- Red 176 / DotsWeilWind: static source joined before first elaboration. -/
/-! The single finite representation sees both clock variables, the
uncut Galois action and the entire cocycle. Its period is explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsWeil.Moving
open DotsCT DotsCT.Bank DotsCT.OddBound AstraSelmer DotsCurve DotsCurve.Tower
open DotsCT.Tame Clock Descent Filter Finset
open scoped Classical Topology
variable {r d n e:ℕ} [hr:Fact r.Prime]
variable {K:Type} [Field K] [CharZero K] {m:K} {b:Γ K→Circle d} {t s:Γ K→ℕ}

theorem wind_pow (hm:m≠0) (hl:m≠1) (hb:Sweep ⊤ b) (hs:Dual ⊤ t s n e)
    {a:ℕ} (hd:d+1≤a) (hn:e+n≤a) (g:Γ K) (x:block m d n e) :
    wind m hb hs (g^(2^a:ℕ)) x=x:=by
  have h₁:b (g^(2^a:ℕ))=0:=by
    rw [hb.pow _ trivial,nsmul_eq_mul]
    have hz:((2^a:ℕ):Circle d)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr
      (pow_dvd_pow _ hd)
    rw [hz,zero_mul]
  have h₂:(2:ℕ)^(e+n)∣s (g^(2^a:ℕ)):=by
    rw [←Nat.modEq_zero_iff_dvd]
    exact (tagpowers hs _ _).trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (pow_dvd_pow _ hn) _))
  apply Subtype.ext
  funext j
  rw [wind_apply,h₁,add_zero,skew_turn,turn_period ((block_mem x j).twist _) h₂]
  funext i
  let v:Vect m e:=⟨x.val j i,(block_mem x j).kill i⟩
  have hw:(2:ℕ)^a • v=0:=by
    obtain ⟨l,hl⟩:=pow_dvd_pow (2:ℕ) (show e≤a by omega)
    rw [hl,mul_comm,mul_smul,show (2:ℕ)^e • v=0 from Subtype.ext v.property,smul_zero]
  exact congrArg Subtype.val (plain_pow (vectors_mod_two hm hl) g hw)

theorem row_commuting {m:ℚ_[r]} (hm:m≠0) (hl:m≠1)
    {b:Γ ℚ_[r]→Circle d} {t s:Γ ℚ_[r]→ℕ} {D:Circle d→Row m}
    (hb:Sweep ⊤ b) (hs:Dual ⊤ t s n e) (hd:Active ⊤ b s n e D)
    {a:ℕ} (ha:d+1≤a) (hn:e+n≤a) (ho:r≠2) (hmod:r≡1 [MOD 2^(a+e)])
    (g f:Γ ℚ_[r]) (j:Circle d) : D j (g*f)=D j (f*g):=by
  letI:=finite_block hm hl d n e
  let z:Γ ℚ_[r]→block m d n e:=fun g=>⟨fun j=>D j g,fun j=>hd.support j g trivial⟩
  have hz:Law (wind m hb hs) z:=by
    intro g f
    apply Subtype.ext
    funext j
    change D j (g*f)=D j g+skew m s n g (D (j+b g) f)
    rw [hd.law j g trivial f trivial,add_comm]
  have hc:Loc z:=block_loc z hd.loc
  have heq:=(affine_commuting ho hmod hz hc (wind_loc hb hs) block_kill
    (wind_pow hm hl hb hs ha hn) g f).1
  exact congrFun (congrArg Subtype.val heq) j

end DotsWeil.Moving
#print axioms DotsWeil.Moving.wind_pow
#print axioms DotsWeil.Moving.row_commuting
end

/- Red 177 / DotsWeilUnwind: static source joined before first elaboration. -/
/-! A finite geometric series in the level-lowering displacement. There
is no denominator depending on any of the two clock widths. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsWeil.Moving
open DotsCT DotsCT.Bank DotsCT.OddBound AstraSelmer DotsCurve DotsCurve.Tower
open DotsCT.Tame Clock Descent Filter Finset
open scoped Classical Topology
variable {r d n e:ℕ} [hr:Fact r.Prime]
variable {K:Type} [Field K] [CharZero K] {m:K} {b:Γ K→Circle d} {t s:Γ K→ℕ}

variable (hm:m≠0) (hl:m≠1) (g:Γ K)

def unwind : ℕ→Geom m→+Geom m
  | 0=>0
  | i+1=>AddMonoidHom.id _ - (unwind i).comp (changePoint hm hl g)

theorem unwind_left {x:Geom m} (h:(2:ℕ)^e • x=0):
    unwind hm hl g e (x+changePoint hm hl g x)=x:=by
  induction e generalizing x with
  | zero=>
    rw [pow_zero,one_smul] at h
    rw [h,map_zero,add_zero,map_zero]
  | succ i ih=>
    rw [unwind,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,AddMonoidHom.comp_apply,
      map_add (changePoint hm hl g),ih (change_lower hm hl g h),add_sub_cancel_right]

theorem unwind_twice {x:Geom m} (h:(2:ℕ)^e • x=0) :
    unwind hm hl g e (act m (g*g) x+x)=(2:ℕ) • x:=by
  have he:act m (g*g) x+x=(2:ℕ) • (x+changePoint hm hl g x):=by
    rw [smul_add,change_twice,two_smul];abel
  rw [he,map_nsmul,unwind_left hm hl g h]

section
variable {m:ℚ_[r]} (hm:m≠0) (hl:m≠1) (g:Γ ℚ_[r])
    (ho:r≠2) (hmod:r≡1 [MOD 2^((e+1)+(e+1))])

include ho hmod in
theorem unwind_commute (f:Γ ℚ_[r]) {x:Geom m} (hx:(2:ℕ)^e • x=0):
    unwind hm hl g e (act m f x)=act m f (unwind hm hl g e x):=by
  induction e generalizing x with
  | zero=>rw [unwind,AddMonoidHom.zero_apply,AddMonoidHom.zero_apply,act_zero]
  | succ i ih=>
    have hmod':r≡1 [MOD 2^((i+1)+(i+1))]:=Nat.ModEq.of_dvd
      (pow_dvd_pow 2 (by omega)) hmod
    rw [unwind,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,AddMonoidHom.comp_apply,
      AddMonoidHom.sub_apply,AddMonoidHom.id_apply,AddMonoidHom.comp_apply,
      change_commute hm hl ho hmod g f hx,
      ih hmod' (change_lower hm hl g hx),act_sub]

include ho hmod in
theorem unwind_skew (s:Γ ℚ_[r]→ℕ) (f:Γ ℚ_[r]) {x:ℕ→Geom m}
    (hx:Fit n e x) (i:ℕ):
    unwind hm hl g e (skew m s n f x i)=
      skew m s n f (fun j=>unwind hm hl g e (x j)) i:=by
  rw [skew_apply,skew_apply,map_sum]
  refine sum_congr rfl fun j _=>?_
  rw [map_nsmul,unwind_commute hm hl g ho hmod f (hx.kill _)]
end

end DotsWeil.Moving
#print axioms DotsWeil.Moving.unwind_left
#print axioms DotsWeil.Moving.unwind_twice
#print axioms DotsWeil.Moving.unwind_commute
#print axioms DotsWeil.Moving.unwind_skew
end
