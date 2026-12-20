import ReciprocalSums.LocalOperators.Ribbon
import ReciprocalSums.DescentCohomology.CTVoice

/-! A root clock over the integral value ring. At precision e,
(ζ−1)^(2^n e)=0, and no nonzero residue was divided out. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Artin
open PowerSeries Matrix
open scoped Classical Matrix
local notation "O" => ℤ_[2]
variable {n a b e:ℕ}

abbrev zeta (n:ℕ) : Store n:=character O n
abbrev gap (n:ℕ) : Store n:=arrow n X

theorem zeta_gap (n:ℕ) : 1+gap n=zeta n :=by
  have h:=specialize_generator (two_mem two_adic_irreducible) n
  rwa [map_add,map_one] at h

theorem two_dvd (n:ℕ) : (2:Store n) ∣ gap n ^ (2^n) :=by
  have h:∀k:ℕ, ∃y:Store n,zeta n ^ (2^k)=1+gap n ^ (2^k)+2*y:=by
    intro k
    induction k with
    | zero=>exact ⟨0,by rw [pow_zero,pow_one,pow_one,mul_zero,add_zero,zeta_gap]⟩
    | succ k ih=>
      obtain ⟨w,hw⟩:=ih
      exact ⟨gap n^(2^k)+2*w*(1+gap n^(2^k)+w),by
        rw [pow_succ,pow_mul,pow_mul,hw]
        ring⟩
  obtain ⟨w,hw⟩:=h n
  rw [zeta,half_period] at hw
  exact ⟨-(1+w),by linear_combination -hw⟩

theorem gap_bound (hf:2^n*e≤b) : (2:Store n)^e ∣ gap n^b :=by
  refine (pow_dvd_pow_of_dvd (two_dvd n) e).trans ?_
  rw [←pow_mul]
  exact pow_dvd_pow _ hf

def Depth {M:Type} [AddCommGroup M] (e:ℕ) (f:Store n→+M):Prop:=
  ∀z,(2:ℕ)^e • f z=0

variable {M:Type} [AddCommGroup M] {f:Store n→+M}

theorem Depth.more (h:Depth e f) (he:e≤a): Depth a f:=by
  intro z
  obtain ⟨k,hk⟩:=pow_dvd_pow (2:ℕ) he
  rw [hk,mul_comm,mul_smul,h z,smul_zero]

theorem Depth.loss (h:Depth e f) {x:Store n} (hx:(2:Store n)^e∣x) : f x=0:=by
  obtain ⟨z,rfl⟩:=hx
  rw [show (2:Store n)^e*z=(2:ℕ)^e • z by simp [nsmul_eq_mul],map_nsmul,h z]

theorem Depth.compare (h:Depth e f) {x y:Store n} (hxy:(2:Store n)^e∣x-y)
    (z:Store n): f (x*z)=f (y*z):=by
  rw [←sub_eq_zero,←map_sub,←sub_mul]
  exact h.loss (dvd_mul_of_dvd_left hxy z)

theorem Depth.digit (h:Depth a f) (u:O) (z:Store n):
    f (arrow n (C u)*z)=(PadicInt.toZModPow a u).val • f z :=by
  have hd : (2:O)^a ∣ u-(PadicInt.toZModPow a u).val:=by
    rw [←Ideal.mem_span_singleton,show (2:O)=((2:ℕ):O) by norm_num,←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,
      map_natCast,ZMod.natCast_zmod_val,sub_self]
  have hg:=map_dvd ((arrow n).comp C) hd
  simp only [RingHom.comp_apply,map_pow,map_ofNat,map_sub,map_natCast] at hg
  rw [h.compare hg z,←nsmul_eq_mul,map_nsmul]

def short (b:ℕ) (g:Line):Line:=∑j∈Finset.range b,C (coeff j g)*X^j

theorem short_left (g:Line) (b:ℕ) : X^b ∣ g-short b g :=by
  rw [X_pow_dvd_iff]
  intro i hi
  simp only [short,map_sub,map_sum,coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_range.mpr hi),sub_self]

theorem Depth.apply (h:Depth e f) (hd:2^n*e≤b) (he:e≤a) (g:Line) (z:Store n) :
    f (arrow n g*z)=
      ∑j∈Finset.range b,(PadicInt.toZModPow a (coeff j g)).val • f (gap n^j*z) :=by
  have hx:=map_dvd (arrow n) (short_left g b)
  rw [map_pow,map_sub] at hx
  rw [h.compare ((gap_bound hd).trans hx),short,map_sum,Finset.sum_mul,map_sum]
  exact Finset.sum_congr rfl fun j _=>by rw [map_mul (arrow n),map_pow (arrow n),mul_assoc,(h.more he).digit]

theorem Depth.agree (h:Depth e f) (hd:2^n*e≤b) (g g':Line) (z:Store n)
    (he:∀j<b,PadicInt.toZModPow e (coeff j g)=PadicInt.toZModPow e (coeff j g')) :
    f (arrow n g*z)=f (arrow n g'*z):=by
  rw [h.apply hd le_rfl,h.apply hd le_rfl]
  exact Finset.sum_congr rfl fun j hj=>by rw [he j (Finset.mem_range.mp hj)]

end ReciprocalSums.DescentCohomology.Radial
end

/-! Integral chart of the actual strict group. The same
T probes that present ALL integral relations give every root-signed
packet, with no denominator 2^n for projecting to that packet. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Artin
open PowerSeries Matrix ReciprocalSums.DescentCohomology.Dual
open scoped Classical Matrix
variable {a b e n:ℕ} {J:Type} [Fintype J]
abbrev Sender (M:Type) [AddCommGroup M] (n:ℕ):=Store n→+M

section Free
variable {P:Type} [AddCommGroup P] {Y:Module.End ℤ P}
variable {l:J→Dual.Char P} {w:J→Dual.Char (Store n)} {W:Sender P n}

structure Reads (Y:Module.End ℤ P) (l:J→Dual.Char P) (W:Sender P n) (w:J→Dual.Char (Store n)):Prop where
  gap_action : ∀z, Y (W z)=W (gap n*z)
  first : ∀i z,l i (W z)=w i z

theorem note_surj (x:Dual.Circle) (hx:(2:ℕ)^a • x=0) :
    ∃z:ℤ_[2],Centre.note a z=x:=by
  obtain ⟨j,hj⟩:=packed _ hx
  refine ⟨j.val,?_⟩
  change (PadicInt.toZModPow a (j.val:ℤ_[2])).val • pulse a=x
  rw [map_natCast,ZMod.val_natCast_of_lt j.isLt,hj]

theorem packet (h2:∀x:P,(2:ℕ)^a • x=0) (hY:Y^(b+1)=0)
    (hi:Function.Injective (probes Y l (b+1)))
    (hc:Nat.card P=(2^a)^(Fintype.card J*(b+1)))
    (he:e≤a) (hb:2^n*e≤b+1) (hw:∀i,Depth e (w i)) :
    ∃W:Sender P n, Reads (n:=n) (P:=P) Y l W w :=by
  have hz (z:Store n) : ∃x:P,∀j t,l j ((Y^t) x)=w j (gap n^t*z):=by
    choose u hu using fun q:J×Fin (b+1)=>
      note_surj _ (((hw q.1).more he) (gap n^q.2.val*z))
    obtain ⟨x,hx⟩:=Centre.prescribe (a:=a) (M:=P) (b:=b+1) Y l h2 hi hc u
    refine ⟨x,fun j t=>?_⟩
    by_cases ht:t<b+1
    · exact (hx (j,⟨t,ht⟩)).trans (hu (j,⟨t,ht⟩))
    · have hh:=le_of_not_gt ht
      have hp:Y^t=0:=by
        rw [←Nat.add_sub_of_le hh,pow_add,hY,zero_mul]
      rw [hp,LinearMap.zero_apply,map_zero,(hw j).loss
        (dvd_mul_of_dvd_left (gap_bound (hb.trans hh)) z)]
  choose X hX using hz
  let A:Sender P n:={
    toFun:=X
    map_zero':=by
      apply hi
      funext q
      change l q.1 ((Y^q.2.val) (X 0))=l q.1 ((Y^q.2.val) 0)
      rw [hX,mul_zero,map_zero,map_zero,map_zero]
    map_add':=by
      intro u v
      apply hi
      funext q
      change l q.1 ((Y^q.2.val) (X (u+v)))=l q.1 ((Y^q.2.val) (X u+X v))
      rw [hX,mul_add,map_add,map_add,map_add,hX,hX] }
  refine ⟨A,fun z=>?_,fun j z=>?_⟩
  · apply hi
    funext q
    change l q.1 ((Y^q.2.val) (Y (X z)))=l q.1 ((Y^q.2.val) (X (gap n*z)))
    rw [←mul_apply_eq_comp,←pow_succ,hX,hX,pow_succ,mul_assoc]
  · change l j (X z)=w j z
    simpa only [pow_zero,one_apply_eq_self,one_mul] using hX z j 0

omit [Fintype J] in
theorem Reads.shifts (h:Reads (n:=n) (P:=P) Y l W w) (z:Store n) (i:ℕ):
    (Y^i) (W z)=W (gap n^i*z):=by
  induction i with
  | zero=>simp
  | succ i ih=>rw [pow_succ',mul_apply_eq_comp,ih,h.gap_action,pow_succ',mul_assoc]

omit [Fintype J] in
theorem Reads.unique (h:Reads (n:=n) (P:=P) Y l W w) {Z:Sender P n} (h':Reads (n:=n) (P:=P) Y l Z w)
    (hi:Function.Injective (probes Y l (b+1))) : W=Z:=by
  apply AddMonoidHom.ext
  intro z
  apply hi
  funext q
  change l q.1 ((Y^q.2.val) (W z))=l q.1 ((Y^q.2.val) (Z z))
  rw [h.shifts,h'.shifts,h.first,h'.first]

omit [Fintype J] in
theorem Reads.depth (h:Reads (n:=n) (P:=P) Y l W w) (hi:Function.Injective (probes Y l (b+1)))
    (hw:∀i,Depth e (w i)) : Depth e W:=by
  intro z
  apply hi
  rw [map_nsmul,map_zero]
  funext q
  change (2:ℕ)^e • l q.1 ((Y^q.2.val) (W z))=0
  rw [h.shifts,h.first,hw q.1 _]

def transpose_action (A:Matrix J J (Store n)) (w:J→Dual.Char (Store n))
    (i:J):Dual.Char (Store n) where
  toFun z:=∑j,w j (A i j*z)
  map_zero':=by simp
  map_add' u v:=by simp only [mul_add,map_add,Finset.sum_add_distrib]

variable {Z:Module.End ℤ P}

structure Slide (a b:ℕ) (Y Z:Module.End ℤ P) (l:J→Dual.Char P) (A:Axis J) : Prop where
  comm : ∀x,Y (Z x)=Z (Y x)
  move : ∀i x,l i (Z x)=∑j,∑k∈Finset.range (b+1),
           (PadicInt.toZModPow a (coeff k (A i j))).val • l j ((Y^k) x)

omit [Fintype J] in
theorem Reads.value (h:Reads (n:=n) (P:=P) Y l W w) (he:e≤a) (hb:2^n*e≤b+1)
    {i:J} (hw:Depth e (w i)) (g:Line) (z:Store n):
    (∑k∈Finset.range (b+1),(PadicInt.toZModPow a (coeff k g)).val • l i ((Y^k) (W z)))=
      w i (arrow n g*z):=by
  rw [hw.apply hb he]
  exact Finset.sum_congr rfl fun j _=>by rw [h.shifts,h.first]

theorem Reads.advance (h:Reads (n:=n) (P:=P) Y l W w) (he:e≤a)
    (hb:2^n*e≤b+1) (hw:∀i,Depth e (w i))
    {A:Axis J} (ha:Slide a b Y Z l A):
    Reads (n:=n) (P:=P) Y l (Z.toAddMonoidHom.comp W) (transpose_action (cycle n A) w):=by
  refine ⟨fun z=>?_,fun i z=>?_⟩
  · change Y (Z (W z))=Z (W (gap n*z))
    rw [ha.comm,h.gap_action]
  · exact (ha.move i (W z)).trans (Finset.sum_congr rfl fun j _=>h.value he hb (hw j) (A i j) z)

end Free

variable {K:Type} [Field K] {m D:K} {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}
  {c:ℕ}

theorem cell_slide [DecidableEq J] {A:Axis J} {l:J→Dual.Char (Cell m D s v I F a b c)}
    (ha:∀j,IntegralRow l (Pencil A j)) :
    Slide a b Artin.T Artin.U l A:=by
  refine ⟨fun x=>by rw [commute],fun i x=>?_⟩
  have hh:=ha i x
  simp only [Pencil,Matrix.sub_apply,map_sub,Finset.sum_sub_distrib,sub_eq_zero] at hh
  rw [Finset.sum_eq_single i] at hh
  · simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,paired_U] at hh
    simpa only [RingHom.mapMatrix_apply,Matrix.map_apply,paired_put] using hh
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

end ReciprocalSums.DescentCohomology.Radial
end

/-! The root clock lives on the actual geometric cochains
over K, not merely on characters of the abstract presentation. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Artin
open PowerSeries Matrix ReciprocalSums.DescentCohomology.Dual ReciprocalSums.EllipticCurves.Tower
open scoped Classical Matrix
variable {K:Type} [Field K] {m D:K} {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}
   {a b c n e:ℕ} {J:Type}

variable {W:Sender (Cell m D s v I F a b c) n}

abbrev Dial (n:ℕ):=ZMod (2^(n+1))

def tag (j:Dial n) : Store n:=zeta n^j.val

theorem tag_val (n j:ℕ): tag (j:Dial n)=zeta n^j :=by
  rw [tag,ZMod.val_natCast]
  conv_rhs => rw [←Nat.mod_add_div j (2^(n+1))]
  rw [pow_add (zeta n),pow_mul (zeta n),zeta,(character_primitive ℤ_[2] n).pow_eq_one,one_pow,mul_one]

theorem tag_slide (j:Dial n) (k:ℕ):tag (j+(k:Dial n))=zeta n^k*tag j:=by
  have hh:j+(k:Dial n)=((k+j.val:ℕ):Dial n):=by rw [Nat.cast_add,ZMod.natCast_zmod_val,add_comm]
  rw [hh,tag_val,pow_add]
  rfl

theorem tag_opp (j:Dial n):tag (j+2^n)= -tag j:=by
  have hh:=tag_slide j (2^n)
  rw [Nat.cast_pow,Nat.cast_ofNat,zeta,half_period,neg_one_mul] at hh
  exact hh

private theorem sum_edges {M:Type} [AddCommMonoid M] (i j:ℕ) (f:ℕ→M)
    (hf:∀k,i<k∨j<k→f k=0):
    (∑k∈Finset.range (i+1),f k)=∑k∈Finset.range (j+1),f k :=by
  rcases le_total i j with h|h
  · exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun k _ hk=>
      hf k (Or.inl (by simp at hk;omega))
  · exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) (f:=f) fun k _ hk=>
      hf k (Or.inr (by simp at hk;omega))).symm

theorem sweep {M:Type} [AddCommGroup M] (V:Store n→+M) (z:Store n)
    (h:∀k,b<k→V (gap n^k*z)=0) (s:ℕ):
    (∑k∈Finset.range (b+1),s.choose k • V (gap n^k*z))=V (zeta n^s*z):=by
  refine (sum_edges b s (fun k=>s.choose k • V (gap n^k*z)) ?_).trans ?_
  · intro k hk
    rcases hk with hk|hk
    · rw [h k hk,smul_zero]
    · rw [Nat.choose_eq_zero_of_lt hk,zero_smul]
  · rw [←zeta_gap,add_comm (1:Store n),add_pow,Finset.sum_mul,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [one_pow,mul_one,←map_nsmul,nsmul_eq_mul]
    exact congrArg V (by ring)

def rowSpot (W:Sender (Cell m D s v I F a b c) n) (σ:Γ K) (i j:ℕ):Store n→+ReciprocalSums.SelmerCompanions.Geom m D where
  toFun z:=(W z).val σ i j
  map_zero':=by rw [map_zero];rfl
  map_add' x y:=by rw [map_add];rfl

structure Flows (W:Sender (Cell m D s v I F a b c) n) : Prop where
  shifts : ∀z:Store n,∀k:ℕ, (Artin.T^k) (W z)=W (gap n^k*z)

theorem Flows.of_step (h:∀z:Store n,Artin.T (W z)=W (gap n*z)):Flows W:=by
  constructor
  intro z k
  induction k with
  | zero=>simp
  | succ k ih=>rw [pow_succ',mul_apply_eq_comp,ih,h,pow_succ',mul_assoc]

theorem Flows.cross (h:Flows W) (σ τ:Γ K) (i:ℕ) (z:Store n) :
    (W z).val (σ*τ) 0 i=(W z).val σ 0 i+
      ∑u∈Finset.range (c+1),(v σ).choose u •
        ReciprocalSums.SelmerCompanions.act m D σ ((W (zeta n^(s σ)*z)).val τ 0 (i+u)) :=by
  rw [(W z).property.2.2.2.2.2 σ τ,Pi.add_apply,Pi.add_apply,wave_apply]
  congr 1
  simp only [Finset.smul_sum,Nat.zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _=>?_
  let V:Store n→+ReciprocalSums.SelmerCompanions.Geom m D:=
    (v σ).choose u • ((ReciprocalSums.SelmerCompanions.actHom m D σ).comp (rowSpot W τ 0 (i+u)))
  have hv (k:ℕ): V (gap n^k*z)=(v σ).choose u • ReciprocalSums.SelmerCompanions.act m D σ ((W z).val τ k (i+u)):=by
    change (v σ).choose u • ReciprocalSums.SelmerCompanions.act m D σ ((W (gap n^k*z)).val τ 0 (i+u))=_
    rw [←h.shifts,t_power,zero_add]
  have hz (k:ℕ) (hk:b<k) : V (gap n^k*z)=0:=by
    rw [hv,(W z).property.2.1 τ k _ (Or.inl hk),ReciprocalSums.SelmerCompanions.act_zero,smul_zero]
  refine Eq.trans ?_ (sweep V z hz (s σ))
  exact Finset.sum_congr rfl fun k _=>by rw [hv]

def board (W:Sender (Cell m D s v I F a b c) n) (j:Dial n) (σ:Γ K) (i:ℕ) : ReciprocalSums.SelmerCompanions.Geom m D:=
  (W (tag j)).val σ 0 i

theorem Flows.active (h:Flows W) (hd:Depth e W):
    (∀j σ i,(2:ℕ)^e • board W j σ i=0) ∧
    (∀j σ i,c < i →board W j σ i=0) ∧
    (∀j i,Loc fun σ=>board W j σ i) ∧
    (∀j σ,σ∈I→∀i,board W j σ i=0) ∧
    (∀j σ i,board W j (resGal F σ) i=0) ∧
    (∀j σ i,board W (j+2^n) σ i= -board W j σ i) ∧
    ∀j σ τ i,board W j (σ*τ) i=board W j σ i+
      ∑u∈Finset.range (c+1),(v σ).choose u • ReciprocalSums.SelmerCompanions.act m D σ
        (board W (j+(s σ:Dial n)) τ (i+u)) :=by
  refine ⟨fun j σ i=>?_,fun j σ i hi=>(W (tag j)).property.2.1 σ 0 i (Or.inr hi),
    fun j i=>(W (tag j)).property.2.2.1 0 i,fun j σ hσ i=>?_,fun j σ i=>?_,
    fun j σ i=>?_,fun j σ τ i=>?_⟩
  · exact congrArg (fun x:(Cell m D s v I F a b c)=>x.val σ 0 i) (hd (tag j))
  · rw [board,(W (tag j)).property.2.2.2.1 σ hσ];rfl
  · rw [board,(W (tag j)).property.2.2.2.2.1 σ];rfl
  · rw [board,tag_opp,map_neg];rfl
  · simp only [board,tag_slide]
    exact h.cross σ τ i (tag j)

theorem Depth.detect {M:Type} [AddCommGroup M] {V:Store n→+M}
    (hv:Depth e V) (hz:∀j,V (tag j)=0) (z:Store n) : V z=0:=by
  have hk:∀k:ℕ,∀i:Dial n,V (gap n^k*tag i)=0:=by
    intro k
    induction k with
    | zero=>simpa using hz
    | succ k ih=>
      intro i
      have h:gap n*tag i=tag (i+((1:ℕ):Dial n))-tag i:=by
        rw [tag_slide,pow_one,←zeta_gap,add_mul,one_mul,add_sub_cancel_left]
      rw [pow_succ,mul_assoc,h,mul_sub,map_sub,ih,ih,sub_zero]
  obtain ⟨g,rfl⟩:=specialize_surj (two_mem two_adic_irreducible) n z
  have ho:tag (0:Dial n)=1:=by simp [tag]
  change V (arrow n g)=0
  rw [←mul_one (arrow n g),hv.apply (b:=2^n*e) le_rfl le_rfl]
  exact Finset.sum_eq_zero fun j _=>by rw [←ho,hk,smul_zero]

theorem Flows.detect (h:Flows W) (hd:Depth e W)
    (hz:∀j σ i,board W j σ i=0):
    ∀z,W z=0:=by
  have h0 (σ:Γ K) (i:ℕ) (z:Store n):(W z).val σ 0 i=0:=by
    have hh:Depth e (rowSpot W σ 0 i):=by
      intro u
      exact congrArg (fun x:(Cell m D s v I F a b c)=>x.val σ 0 i) (hd u)
    exact hh.detect (fun j=>hz j σ i) z
  intro z
  apply Subtype.ext
  funext σ i j
  have hh:=h0 σ j (gap n^i*z)
  rw [←h.shifts,t_power,zero_add] at hh
  exact hh

end ReciprocalSums.DescentCohomology.Radial
end

/-! An exact finite root quotient for every retained moving
stage. At fixed e the same limiting matrix acts on every U translate,
not just up to unspecified error or on a chosen finite test vector. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Scarcity ReciprocalSums.DescentCohomology.Artin
open PowerSeries Matrix ReciprocalSums.DescentCohomology.Dual ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Limit
open scoped Classical Matrix
variable {n a b c e d:ℕ} {J:Type} [Fintype J]
  {w:J→Dual.Char (Store n)}

theorem transpose_kill (hw:∀j,Depth e (w j)) (A:Matrix J J (Store n)) :
    ∀j,Depth e (transpose_action A w j) := by
  intro j z
  change (2:ℕ)^e • (∑ k,w k (A j k*z))=0
  rw [Finset.smul_sum]
  exact Finset.sum_eq_zero fun k _=>hw k _

theorem transpose_1 [DecidableEq J] (w:J→Dual.Char (Store n)):
    transpose_action 1 w=w:=by
  funext i
  apply AddMonoidHom.ext
  intro z
  change (∑j,w j ((1:Matrix J J (Store n)) i j*z))=w i z
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq,one_mul]
  · intro j _ hj
    simp [Ne.symm hj]
  simp

theorem transpose_comp (A B:Matrix J J (Store n)) (w:J→Dual.Char (Store n)):
    transpose_action A (transpose_action B w)=transpose_action (A*B) w:=by
  funext i
  apply AddMonoidHom.ext
  intro z
  change (∑j,∑k,w k (B j k*(A i j*z)))=∑k,w k ((A*B) i k*z)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _=>?_
  rw [Matrix.mul_apply,Finset.sum_mul,map_sum]
  exact Finset.sum_congr rfl fun j _=>by rw [←mul_assoc,mul_comm (B j k)]

theorem transpose_equal {B L:Mat d} {w:Fin d→Dual.Char (Store n)}
    (hw:∀j,Depth e (w j)) (hf:Fold e (2^n*e) 0 B L):
    transpose_action (cycle n (axle B)) w=transpose_action (cycle n (axle L)) w:=by
  funext i
  apply AddMonoidHom.ext
  intro z
  change (∑j,w j (arrow n (axle B i j)*z))=∑j,w j (arrow n (axle L i j)*z)
  exact Finset.sum_congr rfl fun j _=>(hw j).agree (b:=2^n*e) le_rfl _ _ z fun t ht=>by
    have hh:=hf i j t 0 ht.le le_rfl
    simp only [axle,Matrix.neg_apply,RingHom.mapMatrix_apply,Matrix.map_apply,tip,
      coeff_map,map_neg,←coeff_zero_eq_constantCoeff_apply,hh]

section Moving
variable {Q:Type} [AddCommGroup Q] {Y Z:Module.End ℤ Q}
variable {l:Fin d→Dual.Char Q} {w:Fin d→Dual.Char (Store n)}

def Room (Q:Type) [AddCommGroup Q] (Y Z:Module.End ℤ Q)
    (L:Mat d) (n e b:ℕ) : Prop :=
  ∃l:Fin d→Dual.Char Q, Function.Injective (probes Y l (b+1)) ∧
    ∀w:Fin d→Dual.Char (Store n), (∀i,Depth e (w i)) →
      ∃W:Sender Q n, Depth e W ∧ Reads (n:=n) (P:=Q) Y l W w ∧
        ∀j:ℕ,Reads (n:=n) (P:=Q) Y l ((Z^j).toAddMonoidHom.comp W)
          (transpose_action ((cycle n (axle L))^j) w)

theorem run {B L:Mat d} (hf:Fold e (2^n*e) 0 B L)
    (h2:∀x:Q,(2:ℕ)^a • x=0) (hY:Y^(b+1)=0)
    (hi:Function.Injective (probes Y l (b+1))) (hc:Nat.card Q=(2^a)^(d*(b+1)))
    (ha:Slide a b Y Z l (axle B))
    (he:e≤a) (ht:2^n*e≤b+1):Room Q Y Z L n e b:=by
  have hc':Nat.card Q=(2^a)^(Fintype.card (Fin d)*(b+1)):=by simpa using hc
  refine ⟨l,hi,fun w hw=>?_⟩
  obtain ⟨W,hW⟩:=packet h2 hY hi hc' he ht hw
  refine ⟨W,hW.depth hi hw,hW,?_⟩
  intro j
  induction j with
  | zero=>
    rw [pow_zero,pow_zero,transpose_1]
    exact hW
  | succ j ih=>
    have hz:=transpose_kill hw ((cycle n (axle L))^j)
    have h:=ih.advance he ht hz ha
    have eq:transpose_action (cycle n (axle B)) (transpose_action ((cycle n (axle L))^j) w)=
        transpose_action ((cycle n (axle L))^(j+1)) w:=
      (transpose_equal hz hf).trans ((transpose_comp _ _ w).trans
        (by rw [pow_succ' (cycle n (axle L)) j]))
    rw [←eq,pow_succ' Z]
    exact h
end Moving

open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Relative ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Stage ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups ReciprocalSums.EllipticCurves Filter
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open PowerSeries.WithPiTopology
open scoped Topology PowerSeries.WithPiTopology

variable {K:IntermediateField ℚ AA} {r:ℕ} {m:ℚ}
    {S:Finset ℕ} {ρ:Γ K→*K.fixingSubgroup}
    {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:K.fixingSubgroup→*Digit (height r)} {F:K→+*ℚ_[2]}

abbrev StageCell (m:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (r:ℕ) (ψ:K.fixingSubgroup→*Digit (height r)) (F:K→+*ℚ_[2]) :=
  let a:=cutSize r
  Leaf (m:K) (-1) (qθ ρ θ r) (ψ.comp ρ) (outside ρ r S) F a a (16*a)

def WindowAt (m:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (r:ℕ) (ψ:K.fixingSubgroup→*Digit (height r)) (F:K→+*ℚ_[2])
    (L:Mat d) (n e:ℕ) : Prop :=
  let Q:=StageCell m S ρ θ r ψ F
  Room Q Artin.T Artin.U L n e (cutSize r)

theorem moving_window {B L:Mat d} {R:Set (Mat d)}
    (h:AtMatrix K m r S ρ θ ψ F d B R)
    (hm:Size m S ρ θ r ψ F=(2^cutSize r)^(d*(cutSize r+1)))
    (hf:Fold e (2^n*e) 0 B L)
    (ht:2^n*e≤cutSize r):
    WindowAt m S ρ θ r ψ F L n e:=by
  obtain ⟨A,hA⟩:=Watch.at_linear h
  have hb:B=Pencil (axle B):=by rw [hA,axle_pencil]
  obtain ⟨_,_,_,l,_,_,_,hR,heq,_⟩:=h
  have hle:e≤cutSize r:=le_trans (Nat.le_mul_of_pos_left _ (by positivity:0<2^n)) ht
  have ha:∀i,IntegralRow l (Pencil (axle B) i):=by rw [←hb,heq];exact sheet_relation l hR
  exact run hf Artin.killed Artin.t_zero hR.1 hm (cell_slide ha) hle (Nat.le_succ_of_le ht)

theorem all_windows {ι:Type} {V:Ultrafilter ι} {p:ι→ℕ}
    {φ:∀i:ι,K.fixingSubgroup→*Digit (height (p i))}
    {R:ι→Set (Mat d)} {B:ι→Mat d} {L:Mat d}
    (hp:Tendsto (fun i=>cutSize (p i)) V atTop)
    (hb:∀ᶠ i in V,AtMatrix K m (p i) S ρ θ (φ i) F d (B i) (R i) ∧ Valid (R i) (B i) ∧
      Size m S ρ θ (p i) (φ i) F=(2^cutSize (p i))^(d*(cutSize (p i)+1)))
    (hl:Tendsto B V (𝓝 L)) (n e:ℕ):
    ∀ᶠ i in V,WindowAt m S ρ θ (p i) (φ i) F L n e:=by
  filter_upwards [hb,hp.eventually (eventually_ge_atTop (2^n*e)),
    Limit.freeze hl e (2^n*e) 0] with i hi hti hfi
  exact moving_window hi.1 hi.2.2 hfi hti

end ReciprocalSums.DescentCohomology.Radial
end
