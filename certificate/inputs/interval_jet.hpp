#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
#include <stdexcept>
#include <mpfr.h>

// Elementary arithmetic is enclosed by one outward binary64 step.
// Transcendentals are evaluated with directed MPFR rounding.
struct I {
    double l,h;
    I(double x=0):l(x),h(x){}
    I(double a,double b):l(a),h(b){if(a>b)throw std::runtime_error("reversed interval");}
};
inline double dn(double x){return std::nextafter(x,-INFINITY);}
inline double up(double x){return std::nextafter(x,INFINITY);}
inline I operator+(I a,I b){return I(dn(a.l+b.l),up(a.h+b.h));}
inline I operator-(I a){return I(-a.h,-a.l);}
inline I operator-(I a,I b){return a+(-b);}
inline I operator*(I a,I b){
    double v[]={a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h};
    return I(dn(*std::min_element(v,v+4)),up(*std::max_element(v,v+4)));
}
inline I inv(I a){if(a.l<=0&&a.h>=0)throw std::runtime_error("division across zero");return I(dn(1/a.h),up(1/a.l));}
inline I operator/(I a,I b){return a*inv(b);}
inline I sq(I a){if(a.l>=0)return I(dn(a.l*a.l),up(a.h*a.h));if(a.h<=0)return sq(-a);return I(0,up(std::max(a.l*a.l,a.h*a.h)));}
inline double abshi(I a){return std::max(std::abs(a.l),std::abs(a.h));}
inline double elementary(double x,int operation,mpfr_rnd_t rounding){
    mpfr_t a,b;mpfr_init2(a,64);mpfr_init2(b,64);mpfr_set_d(a,x,MPFR_RNDN);
    if(operation==0)mpfr_log(b,a,rounding);
    else if(operation==1)mpfr_sin(b,a,rounding);
    else if(operation==2)mpfr_cos(b,a,rounding);
    else mpfr_sqrt(b,a,rounding);
    double y=mpfr_get_d(b,rounding);mpfr_clear(a);mpfr_clear(b);return y;
}
inline I log(I a){if(a.l<=0)throw std::runtime_error("log not positive");return I(elementary(a.l,0,MPFR_RNDD),elementary(a.h,0,MPFR_RNDU));}
inline I sin(I a){if(a.l<-1.5||a.h>1.5)throw std::runtime_error("sin outside monotone range");return I(elementary(a.l,1,MPFR_RNDD),elementary(a.h,1,MPFR_RNDU));}
inline I cos(I a){
    if(a.l<-1.5||a.h>1.5)throw std::runtime_error("cos outside checked range");
    if(a.h<0)return cos(-a);
    if(a.l>=0)return I(elementary(a.h,2,MPFR_RNDD),elementary(a.l,2,MPFR_RNDU));
    return I(elementary(std::max(-a.l,a.h),2,MPFR_RNDD),1);
}
inline I sqrt(I a){if(a.l<0)throw std::runtime_error("sqrt not positive");return I(elementary(a.l,3,MPFR_RNDD),elementary(a.h,3,MPFR_RNDU));}
inline I powi(I a,int n){I out(1);for(;n;n>>=1,a=sq(a))if(n&1)out=out*a;return out;}

// Components are value, three first derivatives, and (00,01,02,11,12,22).
constexpr int hx[]={0,0,0,1,1,2},hy[]={0,1,2,1,2,2};
constexpr int tx[]={0,0,0,0,0,0,1,1,1,2},ty[]={0,0,0,1,1,2,1,1,2,2},tz[]={0,1,2,1,2,2,1,2,2,2};
constexpr int hind[3][3]={{4,5,6},{5,7,8},{6,8,9}};
template<int K>struct J {
    std::array<I,K> a;
    J(I x=I(0)){a.fill(I(0));a[0]=x;}
    J(double x):J(I(x)){}
    static J variable(I x,int j){J r(x);r.a[j+1]=I(1);return r;}
};
template<int K>J<K> operator+(const J<K>&x,const J<K>&y){J<K>z;for(int i=0;i<K;i++)z.a[i]=x.a[i]+y.a[i];return z;}
template<int K>J<K> operator-(const J<K>&x){J<K>z;for(int i=0;i<K;i++)z.a[i]=-x.a[i];return z;}
template<int K>J<K> operator-(const J<K>&x,const J<K>&y){return x+(-y);}
template<int K>J<K> operator+(J<K>x,I c){x.a[0]=x.a[0]+c;return x;}
template<int K>J<K> operator+(I c,J<K>x){return x+c;}
template<int K>J<K> operator-(J<K>x,I c){return x+(-c);}
template<int K>J<K> operator-(I c,const J<K>&x){return (-x)+c;}
template<int K>J<K> operator*(J<K>x,I c){for(auto&v:x.a)v=v*c;return x;}
template<int K>J<K> operator*(I c,J<K>x){return x*c;}
template<int K>J<K> operator/(J<K>x,I c){return x*inv(c);}
template<int K>J<K> operator*(const J<K>&x,const J<K>&y){
    J<K>z(x.a[0]*y.a[0]);
    if constexpr(K>=4)for(int i=1;i<4;i++)z.a[i]=x.a[i]*y.a[0]+x.a[0]*y.a[i];
    if constexpr(K>=10)for(int k=0;k<6;k++){int i=hx[k]+1,j=hy[k]+1;
        z.a[k+4]=x.a[k+4]*y.a[0]+x.a[0]*y.a[k+4]+x.a[i]*y.a[j]+x.a[j]*y.a[i];}
    if constexpr(K==20)for(int k=0;k<10;k++){
        int i=tx[k],j=ty[k],l=tz[k];
        z.a[k+10]=x.a[k+10]*y.a[0]+x.a[0]*y.a[k+10]
          +x.a[hind[i][j]]*y.a[l+1]+x.a[hind[i][l]]*y.a[j+1]+x.a[hind[j][l]]*y.a[i+1]
          +x.a[i+1]*y.a[hind[j][l]]+x.a[j+1]*y.a[hind[i][l]]+x.a[l+1]*y.a[hind[i][j]];
    }
    return z;
}
template<int K>J<K> compose(const J<K>&x,I f,I df,I ddf,I dddf=I(0)){
    J<K>z(f);
    if constexpr(K>=4)for(int i=1;i<4;i++)z.a[i]=df*x.a[i];
    if constexpr(K>=10)for(int k=0;k<6;k++)z.a[k+4]=df*x.a[k+4]+ddf*x.a[hx[k]+1]*x.a[hy[k]+1];
    if constexpr(K==20)for(int k=0;k<10;k++){
        int i=tx[k],j=ty[k],l=tz[k];
        z.a[k+10]=df*x.a[k+10]+dddf*x.a[i+1]*x.a[j+1]*x.a[l+1]
          +ddf*(x.a[hind[i][j]]*x.a[l+1]+x.a[hind[i][l]]*x.a[j+1]+x.a[hind[j][l]]*x.a[i+1]);
    }
    return z;
}
template<int K>J<K> inv(const J<K>&x){I y=inv(x.a[0]);return compose(x,y,-sq(y),I(2)*y*sq(y),I(-6)*sq(sq(y)));}
template<int K>J<K> operator/(const J<K>&x,const J<K>&y){return x*inv(y);}
template<int K>J<K> log(const J<K>&x){I y=inv(x.a[0]);return compose(x,log(x.a[0]),y,-sq(y),I(2)*y*sq(y));}
template<int K>J<K> sin(const J<K>&x){return compose(x,sin(x.a[0]),cos(x.a[0]),-sin(x.a[0]),-cos(x.a[0]));}
template<int K>J<K> cos(const J<K>&x){return compose(x,cos(x.a[0]),-sin(x.a[0]),-cos(x.a[0]),sin(x.a[0]));}
template<int K>J<K> sq(const J<K>&x){return compose(x,sq(x.a[0]),I(2)*x.a[0],I(2));}
template<int K>J<K> powi(J<K>a,int n){J<K>out(1);for(;n;n>>=1,a=sq(a))if(n&1)out=out*a;return out;}
