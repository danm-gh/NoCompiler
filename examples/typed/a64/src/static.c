static const int tab[8] = {1,2,3,4,5,6,7,8};
int get(unsigned i){ return i < 8 ? tab[i] : 0; }
static const long big[3] = {10, 20, 30};
long second(void){ return big[1]; }
static const unsigned char msg[5] = "hello";
unsigned char ch(unsigned long i){ return i < 5 ? msg[i] : 0; }
